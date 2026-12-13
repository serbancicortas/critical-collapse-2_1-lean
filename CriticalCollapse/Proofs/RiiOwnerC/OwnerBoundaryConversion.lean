module

public import CriticalCollapse.Proofs.RiiOwnerC.OwnerBoundarySource
public import CriticalCollapse.Proofs.RiiOwnerC.OwnerGammaTransport

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology Calc B0 Elem B0ChainA

/-- Frozen Region II boundary-table algebra (arXiv v1 L.1897--1852): expand
the complete quantified H1--H13 table into the literal owner clauses,
commuting the two differently ordered mixed radius/scalar words within
the closed domain, and enlarge the common coefficient. -/
theorem owner_boundary_table (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    {uIn B C : ℝ} (hB : 0 < B) (hBC : B ≤ C)
    {O r φ : ℝ × ℝ → ℝ}
    (hClosed : IsDoubleNullSolution 3 Λ
      (regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn) O r φ)
    (hBoundary :
      let Dminus := regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          B⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ B * |Real.log (-u)| ∧
          B⁻¹ * |u|⁻¹ ≤ |partialU Dminus φ (u, 0)| ∧
          |partialU Dminus φ (u, 0)| ≤ B * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φ) (u, 0)| ≤ B * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φ))) (u, 0)| ≤
              B * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ B * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus r (u, 0) + 1 / 2| ≤ B * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus r (u, 0) - (kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            B * (|(kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r) (u, 0)| ≤ B * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r (u, 0)| ≤ B ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r))) (u, 0)| ≤
              B * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          B⁻¹ * |u| ^ (c ^ 2) ≤ O (u, 0) ∧ O (u, 0) ≤ B * |u| ^ (c ^ 2) ∧
          |partialU Dminus O (u, 0)| ≤ B * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ B * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              B * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) )
    (hGamma : ∀ u ∈ Ico uIn 0,
      |O (u,0)/partialV (regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn) r (u,0)-
        4*(b0c n^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| ≤
      C*(|4*(b0c n^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| * |u|^(2-alphaC (b0c n)))) :
      let c := b0c n
      let P := regionIIV n c Λ uIn ∪ coneC0Minus uIn
      let dU := partialU P
      let dV := partialV P
      let lΩV := fun p => Real.log (O p)
      let κ := kappaLN n c Λ
      let α := alphaC c
      ∀ u ∈ Set.Ico uIn 0,
        -- `phi on C0-`
        C⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ C * |Real.log (-u)| ∧
        C⁻¹ * |u|⁻¹ ≤ |dU φ (u, 0)| ∧ |dU φ (u, 0)| ≤ C * |u|⁻¹ ∧
        |dV φ (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV (dV φ) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dV (dV (dV φ)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dU (dV φ) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 - 1) ∧
        |dU (dV (dV φ)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) - 1) ∧
        |dV (dV (dU (dV φ))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) - 1) ∧
        -- `r on C0-`
        |r (u, 0) - -u / 2| ≤ C * |u| ^ (c ^ 2 + 2) ∧
        |dU r (u, 0) + 1 / 2| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV r (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
          C * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
        -- `der r on C0-`
        |r (u, 0)| ≤ C * |u| ∧
        |dV r (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 + 1) ∧
        |dV (dV r) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) + 1) ∧
        |dV (dV (dV r)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) + 1) ∧
        |dV (dV (dV (dV r))) (u, 0)| ≤ C * |u| ^ (4 * (c ^ 2 + 1) + 1) ∧
        |dU r (u, 0)| ≤ C ∧
        |dU (dV r) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dU (dV (dV r)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dU (dV (dV (dV r))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dV (dV (dV (dU (dV r)))) (u, 0)| ≤ C * |u| ^ (4 * (c ^ 2 + 1)) ∧
        -- `Omega on C0-`
        C⁻¹ * |u| ^ (c ^ 2) ≤ O (u, 0) ∧ O (u, 0) ≤ C * |u| ^ (c ^ 2) ∧
        |dU O (u, 0)| ≤ C * |u| ^ (c ^ 2 - 1) ∧
        |dV lΩV (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV (dV lΩV) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dV (dV (dV lΩV)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dU (dV lΩV) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 - 1) ∧
        |dU (dV (dV lΩV)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) - 1) ∧
        |dV (dV (dU (dV lΩV))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) - 1) ∧
        -- limit of `approx formula for gamma in RII` at `V = 0`
        |O (u, 0) / dV r (u, 0) - 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| ≤
          C * (|4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| * |u| ^ (2 - α)) := by
  have hcn := b0c_sq_eq n hn
  have hCi : C⁻¹ ≤ B⁻¹ := inv_anti₀ hB hBC
  have upH {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ B*x) : y ≤ C*x :=
    hy.trans (mul_le_mul_of_nonneg_right hBC hx)
  have loH {x y : ℝ} (hx : 0 ≤ x) (hy : B⁻¹*x ≤ y) : C⁻¹*x ≤ y :=
    (mul_le_mul_of_nonneg_right hCi hx).trans hy
  dsimp only
  intro u hu0
  obtain ⟨p1,p2,pu1,pu2,pv,puv,rerr,ruerr,rvκ,rv,ru,ruv,o1,o2,ou,lv,luv⟩ := hBoundary u hu0
  have vφ1 := pv 1 (by omega) (by omega)
  have vφ2 := pv 2 (by omega) (by omega)
  have vφ3 := pv 3 (by omega) (by omega)
  have uvφ1 := puv 1 (by omega) (by omega)
  have uvφ2 := puv 2 (by omega) (by omega)
  have uvφ3 := puv 3 (by omega) (by omega)
  have vr0 := rv 0 (by omega)
  have vr1 := rv 1 (by omega)
  have vr2 := rv 2 (by omega)
  have vr3 := rv 3 (by omega)
  have vr4 := rv 4 (by omega)
  have uvr1 := ruv 1 (by omega) (by omega)
  have uvr2 := ruv 2 (by omega) (by omega)
  have uvr3 := ruv 3 (by omega) (by omega)
  have uvr4 := ruv 4 (by omega) (by omega)
  have vl1 := lv 1 (by omega) (by omega)
  have vl2 := lv 2 (by omega) (by omega)
  have vl3 := lv 3 (by omega) (by omega)
  have uvl1 := luv 1 (by omega) (by omega)
  have uvl2 := luv 2 (by omega) (by omega)
  have uvl3 := luv 3 (by omega) (by omega)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.reduceSub,
    Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Real.rpow_one,zero_mul,zero_add,one_mul] at vφ1 vφ2 vφ3 uvφ1 uvφ2 uvφ3 vr0 vr1 vr2 vr3 vr4 uvr1 uvr2 uvr3 uvr4 vl1 vl2 vl3 uvl1 uvl2 uvl3
  have hInterior : regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn ⊆
      closure (interior (regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn)) := by
    have hDense := reg41_union_subset_closure hn hΛ (uIn := uIn)
    rw [b0Region_eq_regionIIV hn hcn Λ uIn,b0Cone_eq_coneC0Minus] at hDense
    exact hDense.trans ((closure_minimal
      ((RiiOwnerB.regionIIV_calculus hn hcn hΛ).2.trans
        (closure_mono (interior_mono subset_union_left)))) isClosed_closure)
  have hpP : (u,0) ∈ regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn :=
    Or.inr ⟨hu0.1,hu0.2,rfl⟩
  let P := regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn
  have commOn {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f P) :
      EqOn (partialU P (partialV P (partialV P f)))
        (partialV P (partialU P (partialV P f))) P :=
    fun p hp => DoubleNull.partialU_partialV_comm (Calc.contDiffOn_partialV hClosed.2.1 hf)
      hClosed.2.1 hp (hInterior hp)
  rw [← commOn hClosed.2.2.2.2.1 hpP] at uvφ2
  rw [← commOn (hClosed.2.2.2.1.of_le (by norm_num)) hpP] at uvr2
  rw [← commOn (hClosed.2.2.1.log (fun p hp => (hClosed.2.2.2.2.2.1 p hp).ne')) hpP] at uvl2
  -- The third-radius mixed word is commuted once more below.
  refine ⟨loH (by positivity) p1,upH (by positivity) p2,loH (by positivity) pu1,
    upH (by positivity) pu2,upH (by positivity) vφ1,upH (by positivity) vφ2,
    upH (by positivity) vφ3,upH (by positivity) uvφ1,upH (by positivity) uvφ2,
    upH (by positivity) uvφ3,upH (by positivity) rerr,upH (by positivity) ruerr,
    upH (by positivity) rvκ,upH (by positivity) vr0,upH (by positivity) vr1,
    upH (by positivity) vr2,upH (by positivity) vr3,upH (by positivity) vr4,
    ru.trans hBC,upH (by positivity) uvr1,upH (by positivity) uvr2,?_,
    upH (by positivity) uvr4,loH (by positivity) o1,upH (by positivity) o2,
    upH (by positivity) ou,upH (by positivity) vl1,upH (by positivity) vl2,
    upH (by positivity) vl3,upH (by positivity) uvl1,upH (by positivity) uvl2,
    upH (by positivity) uvl3,hGamma u hu0⟩
  have hh := upH (by positivity) uvr3
  have eR := commOn (hClosed.2.2.2.1.of_le (by norm_num))
  rw [← Calc.partialV_congr eR hpP] at hh
  rw [← DoubleNull.partialU_partialV_comm
    (Calc.contDiffOn_partialV hClosed.2.1
      (Calc.contDiffOn_partialV hClosed.2.1 hClosed.2.2.2.1))
    hClosed.2.1 hpP (hInterior hpP)] at hh
  exact hh

end CriticalCollapse.RiiOwnerC
