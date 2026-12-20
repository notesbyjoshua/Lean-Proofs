import Nonstarred.Cutoff820.CoreThreshold.SideScalar
import Nonstarred.Cutoff820.CoreThreshold.Savings
import Nonstarred.Cutoff820.CoreThreshold.Certificate

namespace Erdos272.Nonstarred.Cutoff820
open Finset

theorem stock_floor {n : ℕ} (hn : 820 ≤ n) (hh : n < 860) :
    240000*(genuineStock n+reducedExceptionBound n)+363*n*n+40*327500*n ≤
      240000*(n.choose 2+1) := by
  have h := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp (scalar_checked hn (by omega))).1
  have hg : genuineStock n = WindowArithmetic.genuine n := by
    rw [genuine_stock_quotient_eval hn]
    simp only [WindowArithmetic.genuine,WindowArithmetic.quotientSum,
      WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel]
  have he : reducedExceptionBound n = WindowArithmetic.exceptions n := by
    rw [reduced_exception_quotient_eval hn]
    simp only [WindowArithmetic.exceptions,WindowArithmetic.quotientSum,
      WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel,id_eq]
  rw [hg,he,Nat.choose_two_right]
  exact h

theorem leaf_floor {n : ℕ} (hn : 820 ≤ n) (hh : n < 886) :
    6*(genuineStock n+reducedExceptionBound n+leafCap n*n)+leafCost n ≤
      6*(n.choose 2+1+2737+leafCap n*(leafCap n+1)/2) := by
  have h := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (scalar_checked hn hh)).2).1
  have hg : genuineStock n = WindowArithmetic.genuine n := by
    rw [genuine_stock_quotient_eval hn]
    simp only [WindowArithmetic.genuine,WindowArithmetic.quotientSum,
      WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel]
  have he : reducedExceptionBound n = WindowArithmetic.exceptions n := by
    rw [reduced_exception_quotient_eval hn]
    simp only [WindowArithmetic.exceptions,WindowArithmetic.quotientSum,
      WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel,id_eq]
  rw [hg,he,Nat.choose_two_right]
  exact h

theorem strict_floor {n : ℕ} (hn : 820 ≤ n) (hh : n < 886) :
    genuineStock n+reducedExceptionBound n+strictCap n*n+4*(n+310) ≤
      n.choose 2+1+2829+primeCredit n+sideCredit n+strictCap n*(strictCap n+1)/2 := by
  have h := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (scalar_checked hn hh)).2).2
  have hg : genuineStock n = WindowArithmetic.genuine n := by
    rw [genuine_stock_quotient_eval hn]
    simp only [WindowArithmetic.genuine,WindowArithmetic.quotientSum,
      WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel]
  have he : reducedExceptionBound n = WindowArithmetic.exceptions n := by
    rw [reduced_exception_quotient_eval hn]
    simp only [WindowArithmetic.exceptions,WindowArithmetic.quotientSum,
      WindowCertificate.quotientSum,finite_sum_icc_as_list,Nat.add_sub_cancel,id_eq]
  rw [hg,he,Nat.choose_two_right]
  exact h

#print axioms strict_floor
#print axioms leaf_floor
#print axioms stock_floor
end Erdos272.Nonstarred.Cutoff820
