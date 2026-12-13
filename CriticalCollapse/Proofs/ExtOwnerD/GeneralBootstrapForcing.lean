module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralEndpointLog
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralForcing

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P, logarithmic and forcing steps: general radius estimates imply all six logarithmic rows and
the actual Taylor-subtracted scalar forcing. The coefficient is chosen
before the bootstrap exponent, endpoints, width and solution. -/
theorem generalized_bootstrap_forcing (k : ℕ) (C R H : ℝ)
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hRC : R ≤ C) (hH : 0 ≤ H) :
    ∃ L A : ℝ, 0 < L ∧ 0 < A ∧
    ∀ (a b T Λ w δ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 → 0 < w → δ ≤ w →
    let I := Icc a b
    let D := I ×ˢ Icc 0 T
    let c := fun j u => ((partialV D)^[j] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ I, ∀ V ∈ Icc 0 T, |u|/R ≤ r (u,V) ∧ r (u,V) ≤ R*|u|) →
    (∀ u ∈ I, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] r) (u,V)| ≤ C*|u|^((j:ℝ)*w+1)) →
    (∀ u ∈ I, ∀ V ∈ Icc 0 T,
      |r (u,V)-r (u,0)| ≤ C*V*|u|^(w+1)) →
    (∀ u ∈ I, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] r) (u,V)-((partialV D)^[j] r) (u,0)| ≤
        C*V*|u|^((j:ℝ)*w+1+δ)) →
    (∀ u ∈ I, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] r) (u,V)| ≤ C*|u|^((j:ℝ)*w)) →
    (∀ u ∈ I, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] r) (u,V)-partialU D ((partialV D)^[j] r) (u,0)| ≤
        C*V*|u|^(((j:ℝ)+1)*w)) →
    (∀ u ∈ I, ∀ j : ℕ, 1 ≤ j → j ≤ k → |c j u| ≤ H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ I, ∀ j ≤ k, |Cm232.mixedV I D j φ (u,0)| ≤ H*|u|^((j:ℝ)*w-1)) →
    (∀ u ∈ I, ∀ V ∈ Icc 0 T,
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun p => Real.log (r p))) (u,V)| ≤ L*|u|^((j:ℝ)*w) ∧
        |((partialV D)^[j] (fun p => Real.log (r p))) (u,0)| ≤ L*|u|^((j:ℝ)*w) ∧
        |((partialV D)^[j] (fun p => Real.log (r p))) (u,V)-
          ((partialV D)^[j] (fun p => Real.log (r p))) (u,0)| ≤ L*V*|u|^((j:ℝ)*w+δ)) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,V)| ≤ L*|u|^((j:ℝ)*w-1) ∧
        |partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,0)| ≤ L*|u|^((j:ℝ)*w-1) ∧
        |partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,V)-
          partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,0)| ≤ L*V*|u|^((j:ℝ)*w-1+δ))) ∧
    (∀ u ∈ I, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |Cm232.renormalizedForcing I D r ψ i (u,V)| ≤ A*V*|u|^(((i:ℝ)+1)*w+δ-1)) := by
  obtain ⟨L,hL,hlogs⟩ := generalized_endpoint_log_weights k C R hC hR hRC
  let B := L+H+1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hLB : L ≤ B := by dsimp [B]; linarith
  have hHB : H ≤ B := by dsimp [B]; linarith
  obtain ⟨A,hA,hforcing⟩ := generalized_forcing_of_log_weights k B hB
  refine ⟨L,A,hL,hA,?_⟩
  intro a b T Λ w δ Ω r φ hab hb ha1 hT hT1 hw hδ
  dsimp only
  intro hs hrange hnormal hinc hdiff hmixed hmdiff hcoef hmix
  let I := Icc a b
  let J := Icc 0 T
  let D := I ×ˢ J
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,hT.le⟩
  have hx (u : ℝ) (hu : u ∈ I) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hrpos : ∀ p ∈ D, 0 < r p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by linarith : 0 < R)).trans_le (hrange p.1 hp.1 p.2 hp.2).1
  have hcl : D ⊆ closure (interior D) := Cm232.product_subset_closure_interior
    ordConnected_Icc ordConnected_Icc
    ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
    ⟨0,h0,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hlog (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) :=
    hlogs D D r r hs.2.1 hs.2.1 hcl hcl hs.2.2.2.1 hs.2.2.2.1 hrpos hrpos
      J J (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hT) u V |u| w δ hV h0
      (hx u hu).1 (hx u hu).2 hw hδ hV.1
      (fun v hv => show (u,v) ∈ D from ⟨hu,hv⟩) (fun v hv => show (u,v) ∈ D from ⟨hu,hv⟩)
      (hrange u hu V hV).1 (hrange u hu V hV).2 (hrange u hu 0 h0).1 (hrange u hu 0 h0).2
      (hnormal u hu V hV) (hnormal u hu 0 h0) (hinc u hu V hV) (hdiff u hu V hV)
      (hmixed u hu V hV) (hmixed u hu 0 h0) (hmdiff u hu V hV)
  refine ⟨hlog,?_⟩
  intro u hu V hV i hi
  apply hforcing a b T Λ w δ Ω r φ hab hT hw hδ hs hrpos u hu V hV
    (hx u hu).1 (hx u hu).2 (hV.2.trans hT1)
  · intro j hj hjk
    exact (hcoef u hu j hj hjk).trans (mul_le_mul_of_nonneg_right hHB (by positivity))
  · intro j hj
    exact (hmix u hu j hj).trans (mul_le_mul_of_nonneg_right hHB (by positivity))
  · intro j hj
    exact ((hlog u hu V hV).2 j hj).2.1.trans (mul_le_mul_of_nonneg_right hLB (by positivity))
  · intro j hj hjk
    exact ((hlog u hu V hV).1 j hj hjk).2.1.trans (mul_le_mul_of_nonneg_right hLB (by positivity))
  · intro j hj
    exact ((hlog u hu V hV).2 j hj).1.trans (mul_le_mul_of_nonneg_right hLB (by positivity))
  · intro j hj hjk
    exact ((hlog u hu V hV).1 j hj hjk).1.trans (mul_le_mul_of_nonneg_right hLB (by positivity))
  · intro j hj hjk
    rw [abs_sub_comm]
    exact ((hlog u hu V hV).1 j hj hjk).2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLB hV.1) (by positivity))
  · intro j hj
    rw [abs_sub_comm]
    exact ((hlog u hu V hV).2 j hj).2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLB hV.1) (by positivity))
  · exact hi

end CriticalCollapse.ExtOwnerD
