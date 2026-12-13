module

public import CriticalCollapse.Proofs.Riabc272.Uniform
public import CriticalCollapse.Proofs.Riabc272.Threshold
public import CriticalCollapse.Proofs.Ria279.Weights

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Ri211 Riabc272

/-- Graph node RR-63A-U, uniform threshold (RR-63A-CLOSE L103–142):
a single H coefficient C0>=3 and one positive cutoff enforce the source
bootstrap threshold and C2PHI/RIB smallness on the full compact box.
Both are fixed before c,K,uIn or any fields; the original domain is retained. -/
theorem rr63aU_cutoff7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C0 ≥ 3, ∃ U > 0, U ≤ 1 ∧ ∀ p ∈ campaignParameters n Λ,
      radiusConstant Λ p.1 ≤ C0 ∧ energyConstant Λ p.1 p.2 ≤ C0 ∧
      gammaConstant Λ p.1 p.2 ≤ C0 ∧ U ≤ bootstrapThreshold Λ p.1 p.2 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ U → C0*(p.2^(-p.1)*x^(2-p.1*(p.1+1))) ≤ 1/64 := by
  obtain ⟨C,hC,U0,hU0,H0⟩ := riaBc_campaign_constants (by omega : 2 ≤ n) hΛ
  let C0 := max 3 C
  have hC03 : 3 ≤ C0 := le_max_left _ _
  have hCC0 : C ≤ C0 := le_max_right _ _
  have hC0 : 0 < C0 := by linarith only [hC03]
  let S := campaignParameters n Λ
  obtain ⟨hSc,hSA⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  let B := fun p : ℝ × ℝ => (1/(64*C0*p.2^(-p.1)))^(1/(2-p.1*(p.1+1)))
  have hBpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < B p := by
    have hK := (hSA hp).2.2
    dsimp only [B]
    positivity
  have hBc : ContinuousOn B S := by
    intro p hp
    have hpar := hSA hp
    have hK : 0 < p.2 := hpar.2.2
    have hpow : ContinuousWithinAt (fun q : ℝ × ℝ => q.2^(-q.1)) S p :=
      continuousWithinAt_snd.rpow continuousWithinAt_fst.neg (Or.inl hK.ne')
    have hm : 0 < 2-p.1*(p.1+1) := by
      nlinarith [mul_pos (by linarith [hpar.2.1] : 0 < 1-p.1)
        (by linarith [hpar.1] : 0 < p.1+2)]
    have hb : ContinuousWithinAt (fun q : ℝ × ℝ => 1/(64*C0*q.2^(-q.1))) S p := by
      fun_prop (disch := positivity)
    have he : ContinuousWithinAt (fun q : ℝ × ℝ => 1/(2-q.1*(q.1+1))) S p := by
      fun_prop (disch := positivity)
    exact hb.rpow he (Or.inl (by positivity))
  by_cases hne : S.Nonempty
  · obtain ⟨p0,hp0,hmin⟩ := hSc.exists_isMinOn hne hBc
    let U := min 1 (min U0 (B p0))
    have hU : 0 < U := lt_min zero_lt_one (lt_min hU0 (hBpos p0 hp0))
    refine ⟨C0,hC03,U,hU,min_le_left _ _,?_⟩
    intro p hp
    obtain ⟨hR,hE,hG,hT⟩ := H0 p hp
    refine ⟨hR.trans hCC0,hE.trans hCC0,hG.trans hCC0,
      ((min_le_right _ _).trans (min_le_left _ _)).trans hT,?_⟩
    intro x hx hxU
    have hxB : x ≤ B p := hxU.trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans (hmin hp))
    have hpA := hSA hp
    have hm : 0 < 2-p.1*(p.1+1) := by
      nlinarith [mul_pos (by linarith [hpA.2.1] : 0 < 1-p.1)
        (by linarith [hpA.1] : 0 < p.1+2)]
    have hq : 0 < 64*C0*p.2^(-p.1) := by have := hpA.2.2; positivity
    have hh := riaBc_power_cutoff hq hm hx hxB
    nlinarith only [hh]
  · refine ⟨C0,hC03,min 1 U0,lt_min zero_lt_one hU0,min_le_left _ _,?_⟩
    intro p hp
    exact (hne ⟨p,hp⟩).elim

end CriticalCollapse.Ria279
