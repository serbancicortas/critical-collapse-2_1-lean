module

public import CriticalCollapse.Proofs.Riabc272.SourceFunctionals
public import CriticalCollapse.Proofs.Riabc272.Threshold
public import CriticalCollapse.Proofs.LocexRi184.Preliminary
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom LocRi191 CentreExt GarfExact Ri211

/-- Graph node RIA-BC, BS3 lapse comparison:
the q_2 and q_3 sublevels imply the source lapse majorant 6 X^(c²).
The truncation is discharged by the positive derivative bound. -/
theorem riaBc_bootstrap_lapse {D G : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c K uIn : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hGD : G ⊆ D)
    (hG : G ⊆ regionK (c^2) K uIn) (hK : 0 < K) (huIn : uIn < 0)
    (hβ : 0 ≤ (2-c^2*(c^2+1))/2)
    (hsmall : |uIn|^((2-c^2*(c^2+1))/2) ≤ 1/4)
    (hb : ∀ p ∈ G, 1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4)
    (h2 : ∀ p ∈ G, bootstrapQ c D Ω r φ 1 p ≤ 1) :
    ∀ p ∈ G, Ω p ≤ 6*(|p.1|/|p.2|)^(c^2) := by
  intro p hp
  have hpR := hG hp
  have hu : p.1 < 0 := hpR.2.1
  have hv : p.2 < 0 := hpR.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)))
  have hp0 : p ∈ D0 := ⟨hpR.2.2.1,hv⟩
  have hw : 0 < |p.1|^((2-c^2*(c^2+1))/2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have habs : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg huIn]
    linarith only [hpR.1]
  have hwsmall := (Real.rpow_le_rpow (abs_nonneg _) habs hβ).trans hsmall
  have hvp : 0 < partialV D r p := by linarith [(hb p hp).1]
  have he := (div_le_one hw).mp (h2 p hp)
  change |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)| ≤ _ at he
  rw [max_eq_left (by linarith [(hb p hp).1])] at he
  have hγp : 0 < gamma c p := mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have hγ := (LocexRi184.preliminary_gamma
    (div_pos (hs.2.2.2.2.2.1 p (hGD hp)) hvp) hγp he (hwsmall.trans (by norm_num : (1/4:ℝ) ≤ 1))).2.2
  rw [abs_of_pos (div_pos (hs.2.2.2.2.2.1 p (hGD hp)) hvp),abs_of_pos hγp] at hγ
  have hγG : gamma c p ≤ 2*(|p.1|/|p.2|)^(c^2) := by
    have hh := (GarfEight.garfEight_lapseSize c hp0).2.2.1
    change GarfExact.lapse c p ≤ (|p.1|/|p.2|)^(c^2) at hh
    change 2*GarfExact.lapse c p ≤ _
    linarith
  have hγle := hγ.trans (mul_le_mul_of_nonneg_left hγG (Real.exp_pos 1).le)
  have hprod := (div_le_iff₀ hvp).mp hγle
  have hexp : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
  have hpow : 0 ≤ (|p.1|/|p.2|)^(c^2) := Real.rpow_nonneg (by positivity) _
  have hvbound := (hb p hp).2
  nlinarith [mul_le_mul_of_nonneg_left hvbound
    (mul_nonneg (Real.exp_pos 1).le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hpow)),
    mul_le_mul_of_nonneg_right hexp hpow]

/-- Graph node RIA-BC, BS3: on every bootstrap
set inside P_s, the same c_0=1/4 and finite M_s work independently of G.
Only the actual source q_i sublevel is assumed. -/
theorem riaBc_bs3 {D G : Set (ℝ × ℝ)} {k : ℕ} {Λ c K uIn s : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hGD : G ⊆ D) (hG : G ⊆ regionCut (c^2) K uIn s)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hc : ∀ t, (t,t) ∈ G → r (t,t) = 0)
    (hΛ : Λ < 0) (hc0 : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (hs0 : s < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    (hq : ∀ i, ∀ p ∈ G, bootstrapQ c D Ω r φ i p ≤ 1) :
    ∀ p ∈ G, (1/4)*(p.2-p.1) ≤ r p ∧
      Ω p ≤ 6*(|uIn|/|s|)^(c^2) := by
  have hβ : 0 ≤ (2-c^2*(c^2+1))/2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-c^2) (by positivity : 0 ≤ c^2+2)]
  have hsmall := (riaBc_threshold_conditions hΛ hc0 hc1 hK (abs_nonneg uIn) hcut).2.1
  have hGR : G ⊆ regionK (c^2) K uIn := fun p hp => (hG hp).1
  have hrad := riaBc_bootstrap_radius hs hGD hGR hpast hc huIn hβ hsmall (hq 2)
  have hlapse := riaBc_bootstrap_lapse hs hGD hGR hK huIn hβ hsmall
    (fun p hp => ⟨(hrad p hp).1,(hrad p hp).2.1⟩) (hq 1)
  intro p hp
  have hpR := hGR hp
  have hv : p.2 < 0 := (hG hp).2.trans_lt hs0
  have hu : p.1 < 0 := hpR.2.1
  have hU : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg huIn]
    linarith only [hpR.1]
  have hV : |s| ≤ |p.2| := by
    rw [abs_of_neg hs0,abs_of_neg hv]
    exact neg_le_neg (hG hp).2
  have hratio : |p.1|/|p.2| ≤ |uIn|/|s| :=
    div_le_div₀ (abs_nonneg _) hU (abs_pos.mpr hs0.ne) hV
  refine ⟨by linarith [(hrad p hp).2.2.1],?_⟩
  exact (hlapse p hp).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hratio (sq_nonneg c)) (by norm_num))

end CriticalCollapse.Riabc272
