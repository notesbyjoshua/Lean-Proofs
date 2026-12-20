"""Additional endpoint specializations. Run after the unchanged endpoint gate."""
from check_endpoint import check_axioms

ORDERS = (821, 841, 1349, 1350, 14399, 14400, 1219999, 1220000)


def main():
    query = "import Nonstarred.Cutoff820.Main\nopen Erdos272.Nonstarred\n"
    for n in ORDERS:
        query += (f"example : ExactValue {n} (Nat.choose {n} 2 + 1) := "
                  f"exact_cutoff_820 {n} (by decide)\n")
    check_axioms(query, ("Erdos272.Nonstarred.exact_cutoff_820",))


if __name__ == "__main__":
    main()
