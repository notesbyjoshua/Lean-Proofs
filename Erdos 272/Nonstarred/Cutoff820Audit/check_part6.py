"""Audit milestone dependencies against the staged local closure."""
from check_endpoint import check_axioms

ROOT = "Erdos272.Nonstarred.Cutoff820.AllOrders."
NAMES = (
    "rank_witnesses", "discount_budget", "Primitive.First.verified",
    "Primitive.box_cell", "Primitive.First.prefix_small", "Primitive.First.family86",
    "Primitive.interval_budget", "high_omitter", "DenseChecks.all_test",
    "DenseChecks.saved", "stock841", "remaining_low", "dense_window",
    "odd_incident", "odd_payment", "even_missing", "odd_budget",
    "Primitive.odd_packing", "even_stock", "Primitive.slot_excess",
    "Primitive.First.slots86", "omitted_square", "positive_wings",
    "enclosure_area", "short_off", "dense_cover", "slot_budget",
    "dense_second", "dense86", "outside_lower", "geometric86",
    "spaced_stock", "step_two_exclusion", "dense_three_eighths",
    "Primitive.Drift.bounds", "Primitive.Drift.improved", "Primitive.Columns.band_ok",
    "Primitive.Columns.checkRow_ok", "Primitive.Columns.small_column",
    "Primitive.Columns.long_column", "Primitive.Columns.prefix_col",
    "Primitive.slots83", "Primitive.slots78", "Primitive.slots75", "Primitive.slots72",
    "Primitive.slots67", "Primitive.slots65", "Primitive.slots58", "Primitive.slots50",
    "fixed_stock", "two_three_stock", "length_area",
    "price_menu", "geometric_menu", "pivot_missing", "oriented_ratio",
    "ratio_exclusion", "dense_seven_twenty_fifths", "shared_rectangle",
    "balanced_rectangle", "center_residue", "aligned_rectangle",
    "real_balanced_stock", "real_aligned_stock", "rooted_real", "root_series",
    "spaced_sum", "second_estimate", "joint_step", "joint_sum", "first_estimate",
    "stock_antitone", "stock_scale", "scale_enclosure", "scale_first", "scale_second",
    "pitch_limit", "stock_box", "product_clamp", "joint_product_mono",
    "simultaneous_estimates", "dense_middle_obstruction",
    "enclosure_cast", "first_positive", "second_positive", "Reference.scale_sums",
    "normalize_middle", "dense_reference", "Reference.enclosure_box",
    "Reference.stock_boxes", "Reference.first_box", "Reference.second_box",
    "Reference.certified_sound", "Reference.dense_upper_of_coverage",
    "Reference.Grid.pass_true", "Reference.Grid.pass_false",
    "Reference.Grid.A_le", "Reference.Grid.S_le", "Reference.Grid.X_eq",
    "Reference.Grid.Q_le", "Reference.Grid.sum_le", "Reference.Grid.first_bound",
    "Reference.Grid.second_bound", "Reference.Grid.check_sound",
    "Reference.reference_coverage", "Reference.dense_upper",
)


def main():
    check_axioms(
        "import Nonstarred.Cutoff820.AllOrders.ReferenceCertificates\n",
        tuple(ROOT + name for name in NAMES),
    )


if __name__ == "__main__":
    main()
