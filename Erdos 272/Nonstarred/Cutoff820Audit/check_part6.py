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
)


def main():
    check_axioms(
        "import Nonstarred.Cutoff820.AllOrders.DenseGeometry\n",
        tuple(ROOT + name for name in NAMES),
    )


if __name__ == "__main__":
    main()
