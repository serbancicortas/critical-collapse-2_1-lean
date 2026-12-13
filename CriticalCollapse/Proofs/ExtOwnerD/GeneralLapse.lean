module

public import CriticalCollapse.Proofs.ExtOwnerA.LapseWeights
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralLog
public import CriticalCollapse.Proofs.ExtOwnerA.PureIntegral
public import CriticalCollapse.Proofs.ExtOwnerB.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P: the quantitative
log-lapse improvement from arbitrary outgoing L2 data, A4 flux and
general preliminary radius/lapse weights on a rectangle. All scalar
and logarithmic coefficient estimates are derived internally. The final
coefficient is independent of epsilon and both bootstrap exponents. -/
theorem generalized_lapse_from_flux (k : ℕ) (w Λ H R C_L : ℝ)
    (hk : 2 ≤ k) (hw : 1 ≤ w) (hH : 0 ≤ H) (hR : 1 ≤ R) (hCL : 0 ≤ C_L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T δ : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
      (c : ℕ → ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 → δ ≤ w →
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |u|/R ≤ r (u,V) ∧ r (u,V) ≤ R*|u|) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] r) (u,V)| ≤ R*|u|^((j:ℝ)*w+1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] r) (u,V)| ≤ R*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, Ω (u,V) ≤ R*|u|^(w-1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ R*|u|^((j:ℝ)*w)) →
    (∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b)) →
    (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k → |c j u| ≤ H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j] φ) (u,0) = c j u) →
    (∀ u ∈ Icc a b, |partialU D φ (u,0)| ≤ H*|u|^(-1:ℝ)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤
          C_L*V*|b|^(((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV D)^[i+1]
        (fun p => φ p-Ren227.taylorVPart k c 0 p)) (u,t))^2) ≤
          V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ C*V*|u|^(((i:ℝ)+1)*w)) ∧
    (C*|a|^(w-δ) ≤ 1/2 → ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ)) := by
  obtain ⟨L,hL,hlogs⟩ := generalized_radius_log_coefficients k R R hR hR
  obtain ⟨A,hA,hAj⟩ := Pa236.p52gPa_lapse_jets k R hR
  let Cl := 2+(k+1)*H
  let P := (k+2)*H+Cl+2
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨C,hC,hbound⟩ := ExtOwnerA.lapse_improvement_of_scalar_bounds k w Λ L P H A C_L
    hk hw hL.le hP hH hA.le hCL
  refine ⟨C,hC,?_⟩
  intro a b T δ Ω r φ c hab hb ha1 hT hT1 hδ
  dsimp only
  intro hs hrange hnormal hmixed hΩ hl hc hcoef hjets hbase hedge hflux
  let D := Icc a b ×ˢ Icc 0 T
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1,mem_univ _⟩
  have hLow := P5a288.pointwise_scalarJets_of_flux c hT hT1 (by linarith) hH
    (show (0:ℝ) ≤ 1 by norm_num) hs.2.1 hDI (Subset.refl D) hs.2.2.2.2.1 hc hcoef hjets
    (by simpa only [one_mul] using hflux)
  have hPure := ExtOwnerA.scalar_pure_integral_of_taylor_flux c hT1 (by linarith) hH
    (show (0:ℝ) ≤ 1 by norm_num) hs.2.1 hDI (Subset.refl D) hs.2.2.2.2.1 hc hcoef
    (by simpa only [one_mul] using hflux)
  have hlog := hlogs a b T w r hab hb hT hs.2.2.2.1 hrange hnormal hmixed
  have hr : ∀ p ∈ D, 0 < r p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by linarith : 0 < R)).trans_le (hrange p.1 hp.1 p.2 hp.2).1
  apply hbound a b T δ Ω r φ hab hb ha1 hT hT1 hδ hs hr
    (fun u hu V hV => ⟨(hlog u hu V hV).2,(hlog u hu V hV).1⟩)
  · intro u hu V hV j hj hjk
    have hinc := hLow u hu (hx u hu).1 (hx u hu).2 V hV j (by omega)
    have hinc' : |((partialV D)^[j] φ) (u,V)-c j u| ≤ Cl*V*|u|^(((j:ℝ)+1)*w) := by
      simpa only [Cl,one_add_one_eq_two] using hinc
    have hh := ExtOwnerB.scalar_weight (hx u hu).1 (hx u hu).2
      ⟨hV.1,hV.2.trans hT1⟩ (by linarith) hCl (hcoef u hu j hj (by omega)) hinc'
    have hHP : H+Cl ≤ P := by dsimp [P]; nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right hHP (by positivity))
  · intro u hu V hV j hj hjk
    have hh := hPure u hu (hx u hu).1 (hx u hu).2 V hV j hj hjk
    have hHP : (k+1)*H+1+1 ≤ P := by dsimp [P]; nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHP hV.1) (by positivity))
  · exact hbase
  · intro u hu V hV i hi
    have hh := hAj D Ω hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 u T |u| w hT (hx u hu).1
      (fun v hv => ⟨hu,hv⟩)
      (fun v hv => (hΩ u hu v hv).trans (by gcongr; nlinarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]))
      (fun j hj hjk v hv => (hl u hu v hv j hj hjk).trans (by gcongr; linarith)) i hi V hV
    convert hh using 1
    rw [← Real.rpow_mul_natCast (hx u hu).1.le,mul_assoc,← Real.rpow_add (hx u hu).1]
    congr 2
    ring
  · exact hedge

end CriticalCollapse.ExtOwnerD
