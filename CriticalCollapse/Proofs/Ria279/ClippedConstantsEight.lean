module

public import CriticalCollapse.Proofs.Ria279.ClippedPowerCutoffEight
public import CriticalCollapse.Proofs.Ria279.ClippedUniformConstantsSeven
public import CriticalCollapse.Proofs.Ria279.UniformCutoffSeven
public import CriticalCollapse.Proofs.Riabc272.LogWeight

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Ri211 Riabc272

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L150,L157–158, Table T2):
the source conversion factor 2^(10*5)*4^5 = 2^60 is incorporated before selecting
one uniform energy/gamma coefficient and both smallness cutoffs. -/
theorem r63b3srcClipped_constants8 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C0 ≥ 3, ∃ Q > 0, ∃ U > 0, U ≤ 1 ∧
    ∀ p ∈ campaignParameters n Λ,
      radiusConstant Λ p.1 ≤ C0 ∧
      energyConstant Λ p.1 p.2 ≤ C0 ∧ gammaConstant Λ p.1 p.2 ≤ C0 ∧
      16*(2^60*C0)*p.2^(-p.1) ≤ Q ∧ 48*(2^60*C0) ≤ Q ∧ 8*(2^60*C0) ≤ Q ∧
      32*(((2^60*C0)/p.1)*p.2^(-p.1)+1+2*gammaLogConstant p.2) ≤ Q ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ U →
        (2^60*C0)*(p.2^(-p.1)*x^(2-p.1*(p.1+1))) ≤ 1/64 ∧
        Q*x^((2-p.1*(p.1+1))/2) ≤ 1/2 := by
  obtain ⟨C0,hC03,U0,hU0,hU01,H0⟩ := rr63aU_cutoff7 hn hΛ
  have hC0 : 0 < C0 := by linarith only [hC03]
  let B := 2^60*C0
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨QE,hQE,HE⟩ := r63b3srcClipped_coefficients7 hn hΛ B hB.le
  obtain ⟨hS,hpar⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  let S := campaignParameters n Λ
  let F := fun p : ℝ × ℝ => 32*((B/p.1)*p.2^(-p.1)+1+2*gammaLogConstant p.2)
  have hFc : ContinuousOn F S := by
    intro p hp
    have hd : 0 < p.1 := by linarith only [(hpar hp).1]
    have hK := (hpar hp).2.2
    have hpow : ContinuousWithinAt (fun q : ℝ × ℝ => q.2^(-q.1)) S p :=
      continuousWithinAt_snd.rpow continuousWithinAt_fst.neg (Or.inl hK.ne')
    dsimp [F,gammaLogConstant]
    fun_prop (disch := positivity)
  have hgamma : ∃ QG > 0, ∀ p ∈ S, F p ≤ QG := by
    by_cases hne : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := hS.exists_isMaxOn hne hFc
      exact ⟨1+|F p|,add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _),fun q hq => (hm hq).trans ((le_abs_self (F p)).trans (le_add_of_nonneg_left zero_le_one))⟩
    · exact ⟨1,zero_lt_one,fun p hp => (hne ⟨p,hp⟩).elim⟩
  obtain ⟨QG,hQG,HG⟩ := hgamma
  let Q := max QE QG
  have hQ : 0 < Q := hQE.trans_le (le_max_left _ _)
  have hmargin : ∀ p ∈ S, 0 < 2-p.1*(p.1+1) := by
    intro p hp
    have hh := hpar hp
    nlinarith [mul_pos (by linarith [hh.2.1] : 0 < 1-p.1) (by linarith [hh.1] : 0 < p.1+2)]
  have hAc : ContinuousOn (fun p : ℝ × ℝ => 64*B*p.2^(-p.1)) S :=
    continuousOn_const.mul (continuousOn_snd.rpow continuousOn_fst.neg (fun p hp => Or.inl (hpar hp).2.2.ne'))
  have hbc : ContinuousOn (fun p : ℝ × ℝ => 2-p.1*(p.1+1)) S := by fun_prop
  obtain ⟨UG,hUG,_,HUG⟩ := r63b3srcClipped_powerCutoff8 hS hAc hbc
    (fun p hp => by have := (hpar hp).2.2; positivity) hmargin
  obtain ⟨UH,hUH,_,HUH⟩ := r63b3srcClipped_powerCutoff8 hS
    (show ContinuousOn (fun _ : ℝ × ℝ => 2*Q) S from continuousOn_const)
    (hbc.div_const 2) (fun _ _ => by positivity) (fun p hp => by have := hmargin p hp; positivity)
  let U := min U0 (min UG UH)
  have hU : 0 < U := lt_min hU0 (lt_min hUG hUH)
  refine ⟨C0,hC03,Q,hQ,U,hU,(min_le_left _ _).trans hU01,?_⟩
  intro p hp
  obtain ⟨hR,hE,hG,_,_⟩ := H0 p hp
  obtain ⟨he1,he2,he3⟩ := HE p hp
  refine ⟨hR,hE,hG,he1.trans (le_max_left _ _),he2.trans (le_max_left _ _),
    he3.trans (le_max_left _ _),(HG p hp).trans (le_max_right _ _),?_⟩
  intro x hx hxU
  have hg := HUG p hp x hx (hxU.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh := HUH p hp x hx (hxU.trans ((min_le_right _ _).trans (min_le_right _ _)))
  dsimp only [B] at hg
  constructor <;> nlinarith only [hg,hh]

end CriticalCollapse.Ria279
