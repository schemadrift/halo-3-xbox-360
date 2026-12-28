//! Partition one unit's file statics without claiming the foreign gaps between them.

use std::ops::Range;

/// Split groups share the compiled object of their original translation unit.
pub(super) fn source(group: &str) -> &str {
    group.split('#').next().unwrap_or(group)
}

pub(super) fn ranges(spans: &[(i64, i64)], split: bool) -> Result<Vec<Range<usize>>, String> {
    let mut groups = Vec::new();
    let mut first = 0;
    for (index, &(address, size)) in spans.iter().enumerate() {
        if size <= 0 || address.checked_add(size).is_none() {
            return Err("invalid file-static BSS extent".into());
        }
        if index == 0 { continue; }
        let previous_end = spans[index - 1].0 + spans[index - 1].1;
        if address < previous_end {
            return Err("overlapping file-static BSS extents".into());
        }
        if address - previous_end >= 16 {
            if !split {
                return Err("non-contiguous file-static BSS extents (enable WPL_SPLIT_BSS=1 to place separate groups)".into());
            }
            groups.push(first..index);
            first = index;
        }
    }
    if !spans.is_empty() { groups.push(first..spans.len()); }
    Ok(groups)
}

/// A native section's last symbol includes alignment padding. It may end at
/// the next retail owner, but no storage belonging to that owner is claimed.
pub(super) fn tail_size(address: i64, native_size: i64, next_owner: i64) -> Result<i64, String> {
    let available = next_owner - address;
    if available >= native_size { return Ok(native_size); }
    if available > 0 && native_size - available <= 7 { return Ok(available); }
    Err(format!("file-static BSS extent of {native_size} bytes overruns the next owner ({available} available)"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_groups_resolve_to_the_original_source() {
        for path in ["tu/networkinglibxbox/network_globals.cpp", "tu/interfacelibxbox/c_controller.cpp"] {
            assert_eq!(source(path), path);
            assert_eq!(source(&format!("{path}#1")), path);
            assert_eq!(source(&format!("{path}#12")), path);
        }
    }

    #[test]
    fn contiguous_layout_is_unchanged() {
        assert_eq!(ranges(&[(0, 4), (4, 8), (16, 4)], false).unwrap(), [0..3]);
        assert!(ranges(&[], false).unwrap().is_empty());
    }

    #[test]
    fn voice_filter_globals_leave_intervening_owners_outside_the_groups() {
        let spans = [(0x8c43bb, 4), (0x8c43e0, 4), (0x8c441c, 4)];
        assert!(ranges(&spans, false).is_err());
        assert_eq!(ranges(&spans, true).unwrap(), [0..1, 1..2, 2..3]);
        assert_eq!(tail_size(0x8c43bb, 4, 0x8c43bc).unwrap(), 1);
        assert_eq!(tail_size(0x8c4388, 48, 0x8c43b4).unwrap(), 44);
        assert_eq!(tail_size(0x80877c, 48, 0x8087a8).unwrap(), 44);
    }

    #[test]
    fn refuses_overlap_and_non_padding_overruns() {
        assert!(ranges(&[(8, 8), (12, 4)], true).is_err());
        assert!(ranges(&[(8, 0)], true).is_err());
        assert!(ranges(&[(i64::MAX, 4)], true).is_err());
        assert!(tail_size(8, 16, 12).is_err());
        assert!(tail_size(8, 4, 8).is_err());
    }
}
