"""Audit milestone dependencies against the staged local closure."""
from check_endpoint import check_axioms

ROOT = "Erdos272.Nonstarred.Cutoff820.AllOrders."
NAMES = (
    "rank_witnesses", "discount_budget", "Primitive.First.verified",
    "Primitive.box_cell", "Primitive.First.prefix_small", "Primitive.First.family86",
    "Primitive.interval_budget", "high_omitter", "DenseChecks.all_test",
    "DenseChecks.saved", "stock841", "remaining_low", "dense_window",
)


def main():
    check_axioms(
        "import Nonstarred.Cutoff820.AllOrders.DenseResidual\n",
        tuple(ROOT + name for name in NAMES),
    )


if __name__ == "__main__":
    main()
