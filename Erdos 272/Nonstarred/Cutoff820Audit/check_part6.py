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
    "short_ap_through_anchors", "SmallChecks.checked", "fixed24", "stock24", "common24",
    "small_ratio", "small_scalar", "small_budget", "other_omitter", "six_contacts",
    "two_short_contacts", "choose3_eq", "tri_loss_bound", "mixed_payment",
    "triple_payment", "interval_coverage", "interval_ap", "disjoint_stock",
    "occupied_estimate", "ceiling_budget", "nonunit_estimate", "few_count", "few_ceiling",
    "long_rows", "small_elementary", "remaining_cases", "Loss.finite", "Loss.sums",
    "Loss.universal", "loss_le_mask", "sieve_quarter", "omitter_price", "underpaid_one",
    "charge_of_count", "few_of_count", "Loss.far_divisor", "sorted_pair", "off_chord",
    "far_step", "far_price", "NearLabel.overlap", "NearLabel.shared", "label_unique",
    "underpaid_count", "omitter_charge", "few_middle", "capped_charge", "quarter_budget",
    "few_range", "high_charge_count", "few_high_oriented", "few_high", "joint_budget",
    "residual", "mixed_slots", "mixed_weight", "ordinary_off", "rooted_quarter", "joint_intervals",
    "phi_nonneg", "arm_rectangle", "arm_site", "arm_slots", "arm_step", "arm_series",
    "nonunit_arm", "Few.passed", "Few.volume_bound", "Few.stock_bound", "Few.cost_bound",
    "Few.covers", "Few.comparison", "Few.scaled", "Few.joint_real", "Few.few_numbers",
    "Few.few_nat", "few_oriented", "few_intermediate", "large_upper", "small_only",
    "support_order", "ordered_contacts", "jain_price", "first_weight", "contact_total_bound",
    "weight_coarse", "crooked_floor", "size_product", "scaled_size", "small_obstruction",
    "gap_price", "corrected_contact", "corrected_price", "corrected_total", "clipped_total",
    "finest_shared", "chain_deficit", "prime_power_deficit", "clipped_obstruction",
    "layer_capacity", "Bridge.ticket_budget", "Bridge.combine",
    "Bridge.hole_exists", "Bridge.hole_unique", "Bridge.side_at", "Bridge.side_exists",
    "Bridge.side_unique", "Bridge.clear_unique", "Bridge.extra_cost", "Bridge.extra_free",
    "Bridge.claim_unique", "Bridge.progression", "bridge_ordered", "bridge_all", "bridge_pairs",
    "Bridge.span_budget", "Bridge.side_slot", "Bridge.loose_count", "Bridge.span_row",
    "Bridge.span_progression", "span_ordered", "span_pairs", "column_pairs",
    "weight_bound", "column_bound", "small_columns", "exact_step_stock",
    "nonunit_saving", "nonunit_step_stock", "gap_stock", "nonunit_direct", "ordinary_stock", "bridge_nonunit",
    "PitchPack.label_count", "PitchPack.pivot", "PitchPack.removed", "PitchPack.residual_count",
    "PitchPack.pitch_count", "scaled_pitch_sum", "scaled_series", "scaled_budget", "scaled_low",
    "Scaled.trial_spec", "Scaled.totals", "Scaled.data_eq", "Scaled.subtotal_eq",
    "Scaled.products", "Scaled.factor_size", "Scaled.correction_cap", "Scaled.corrections",
    "Scaled.passed", "Scaled.numbers", "Scaled.comparison", "Scaled.rounded",
    "Scaled.occupied_scaled", "Scaled.nonunit", "Scaled.finish", "Scaled.contacts",
    "Scaled.index", "Scaled.long_price", "Scaled.normalized", "Scaled.upper",
    "Scaled.parity_bound", "Scaled.small_runs", "Scaled.row_scalar", "Scaled.row_price",
    "width_gap", "CoreAt.width_trace", "CoreAt.width_excludes", "finite_clique", "finite_label",
    "finite_site", "ordered_overlap", "finite_quadratic",
    "Incidence.budget", "Incidence.cross", "finite_off", "finite_pitch",
    "long_core_block", "CoreAt.exterior",
    "Scaled.cubic", "Scaled.coarse", "Scaled.all_corrections",
)


def main():
    check_axioms(
        "import Nonstarred.Cutoff820.AllOrders.BridgeTests\n"
        "import Nonstarred.Cutoff820.AllOrders.FiniteExterior\n"
        "import Nonstarred.Cutoff820.AllOrders.FiniteAssembly\n"
        "import Nonstarred.Cutoff820.AllOrders.ScaledWindow\n"
        "import Nonstarred.Cutoff820.AllOrders.BridgeStock\n",
        tuple(ROOT + name for name in NAMES) + (
            "Erdos272.Nonstarred.upper_scaled_window", "Erdos272.Nonstarred.exact_cutoff_14400",
        ),
    )


if __name__ == "__main__":
    main()
