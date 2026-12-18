import Nonstarred.Cutoff820.ShortCore820.ArithmeticCertificateCore

namespace Erdos272.Nonstarred.Cutoff820.WindowArithmetic

open Lean Elab Command WindowCertificate

/-- This only proposes arithmetic data. The declaration below checks that data
by applying the soundness theorem to a reflexivity proof of each Boolean check. -/
private def boardExpr (n : ℕ) : Expr :=
  let N := n-1
  let m := N.sqrt
  let rowType := mkConst ``QuotientRow
  let rows := (List.range' 1 m).foldr (fun d rest =>
    let q := N/d
    let values := [d,q,N/(d+1),(q+2)^2/4,(d+2)^2/4]
    let row := mkAppN (mkConst ``QuotientRow.mk) (values.map mkNatLit).toArray
    mkApp3 (mkConst ``List.cons [Level.zero]) rowType row rest)
    (mkApp (mkConst ``List.nil [Level.zero]) rowType)
  let values := [m,N/2,Nat.sqrt (729*n/400),17*N/10]
  mkAppN (mkConst ``Board.mk) ((values.map mkNatLit).toArray.push rows)

private def trueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)

elab "core_total_certificate " name:ident hi:num lo:num t:num loss:num : command => do
  let n := hi.getNat
  let l := lo.getNat
  let k := t.getNat
  let d := loss.getNat
  let hn := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit 820) (mkNatLit n) trueRefl
  let value := mkAppN (mkConst ``checked_total)
    #[mkNatLit n,mkNatLit k,mkNatLit l,mkNatLit d,mkNatLit (l*(l-1)/2),mkNatLit (l^2/d),
      boardExpr n,hn,trueRefl,trueRefl,trueRefl,trueRefl]
  let type ← liftTermElabM <| Meta.inferType value
  let declName := (← getCurrNamespace) ++ name.getId
  liftCoreM <| Lean.addDecl (.thmDecl {name := declName, levelParams := [], type, value})
  liftIO <| IO.eprintln s!"certificate checked at {n}"

elab "core_rooted_certificate " name:ident hi:num lo:num : command => do
  let n := hi.getNat
  let l := lo.getNat
  let hn := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit 820) (mkNatLit n) trueRefl
  let value := mkAppN (mkConst ``checked_rooted_pair_total)
    #[mkNatLit n,mkNatLit l,mkNatLit (l*(l-1)/2),boardExpr n,hn,trueRefl,trueRefl,trueRefl]
  let type ← liftTermElabM <| Meta.inferType value
  let declName := (← getCurrNamespace) ++ name.getId
  liftCoreM <| Lean.addDecl (.thmDecl {name := declName, levelParams := [], type, value})
  liftIO <| IO.eprintln s!"certificate checked at {n}"

end Erdos272.Nonstarred.Cutoff820.WindowArithmetic
