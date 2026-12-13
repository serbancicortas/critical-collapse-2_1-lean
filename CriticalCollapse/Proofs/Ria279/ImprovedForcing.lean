module

public import CriticalCollapse.Proofs.Ria279.Split
public import CriticalCollapse.Proofs.Rij276.Forcing
public import CriticalCollapse.Proofs.Rij276.SourceGeometry

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E, E0 (C2PHI-I L146–165; arXiv v1 L.1213): the
source radius errors and background scalar weights give the sharpened
forcing coefficient four, retaining both radius powers. -/
theorem improvedForcing_scalar {r R e q p C X H gU gV : ℝ}
    (hR : 0 < R) (hrR : r ≤ 2*R) (hC : 0 ≤ C)
    (hX : 0 ≤ X)
    (he : |e| ≤ C*r^3*X) (hq : |q| ≤ C*r^2*X) (hp : |p| ≤ C*r^2*X)
    (hgU : |gU| ≤ H) (hgV : |gV| ≤ H) :
    |-(e/(2*R)+q)*gV+(e/(2*R)-p)*gU| ≤ 4*C*r^2*X*H := by
  have heq : |e/(2*R)| ≤ C*r^2*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*R)]
    apply (div_le_iff₀ (by positivity : 0 < 2*R)).2
    have hm := mul_le_mul_of_nonneg_left hrR (show 0 ≤ C*r^2*X by positivity)
    nlinarith only [he,hm]
  have hP : |e/(2*R)+q| ≤ 2*C*r^2*X := (abs_add_le _ _).trans (by linarith only [heq,hq])
  have hQ : |e/(2*R)-p| ≤ 2*C*r^2*X := (abs_sub _ _).trans (by linarith only [heq,hp])
  have h₁ := mul_le_mul hP hgV (abs_nonneg _) (show 0 ≤ 2*C*r^2*X by positivity)
  have h₂ := mul_le_mul hQ hgU (abs_nonneg _) (show 0 ≤ 2*C*r^2*X by positivity)
  have hh := abs_add_le (-(e/(2*R)+q)*gV) ((e/(2*R)-p)*gU)
  simp only [abs_mul,abs_neg] at hh
  nlinarith only [hh,h₁,h₂]

/-- Graph node C2PHI-E, E0 (C2PHI-I L146–165; arXiv v1 L.1213): the
actual source forcing satisfies |F|<=4*C0*r^2*Z on the complete b-past
Region I source domain. This is a proved intermediate clause, with no
forcing or scalar-energy premise. All radius inputs are source H-r. -/
theorem c2phiE_forcing {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    ∀ p ∈ G, |scalarForcing G r c p| ≤
      4*C*(r p)^2*|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2) := by
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hD0 : G ⊆ D0 := (hregion.trans (regionK_subset_D0 hK))
  have hcabs : |c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hc1,sq_nonneg (c+1),sq_nonneg (c-1)]
  intro p hpG
  have hp0 := hD0 hpG
  have hR : 0 ≤ r p := (hdata.1 p hpG).1
  by_cases hdg : p.1 = p.2
  · have hr0 : r p = 0 := (hdata.1 p hpG).2.mpr hdg
    have hq0 : partialU G r p+1/2 = 0 := by
      have hh := hq p hpG
      simp only [hr0,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,min_self,mul_zero] at hh
      exact abs_nonpos_iff.mp hh
    have hp0 : partialV G r p-1/2 = 0 := by
      have hh := hp p hpG
      simp only [hr0,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero] at hh
      exact abs_nonpos_iff.mp hh
    have hRG : radius p = 0 := by dsimp [radius]; rw [hdg]; ring
    simp only [scalarForcing,hr0,hRG,hq0,hp0,sub_self,mul_zero,div_zero,
      neg_zero,zero_mul,add_zero,abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0),le_refl]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp0.1 hdg
    have hRG : 0 < radius p := (garfExact_radius_sign hp0).2.1.mpr hlt
    have hrR : r p ≤ 2*radius p := by
      dsimp [radius]
      linarith only [(hGeo p hpG).2.2.2.2.2,hlt]
    have hV : 0 < |p.2| := abs_pos.mpr hp0.2.ne
    have hB := riaEs_background_weights hcabs hp0
    have hq' : |partialU G r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2) := by
      have hh := (hq p hpG).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0)
      nlinarith only [hh]
    have hr' : |r p-radius p| ≤ C*(r p)^3*(|p.1|/|p.2|)^(c^2) := by
      have hh := (hrr p hpG).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0)
      nlinarith only [hh]
    have hh := improvedForcing_scalar hRG hrR hC0 (Real.rpow_nonneg (by positivity) _)
      hr' hq' (hp p hpG)
      (hB.1.trans hB.2.2) hB.2.1
    have hk := (riaEs_kernel_algebra (d := c^2) (abs_pos.mpr (hp0.1.trans_lt hp0.2).ne) hV).1
    rw [abs_mul] at hh
    change |scalarForcing G r c p| ≤ _ at hh
    calc
      _ ≤ 4*C*(r p)^2*((|p.1|/|p.2|)^(c^2)*(|p.1| *|p.2|)^(-(1:ℝ)/2)) := by nlinarith only [hh]
      _ = _ := by rw [hk]; ring

/-- Graph node C2PHI-E, E1 forcing integrand (C2PHI-I L201–205):
the sharpened forcing bound squares to the exact source 16*C0^2*r^3*Z^2,
including the zero-radius endpoint in the real division convention. -/
theorem c2phiE_forcing_square {r F C Z : ℝ} (hr : 0 ≤ r) (hF : |F| ≤ 4*C*r^2*Z) :
    F^2/r ≤ 16*C^2*r^3*Z^2 := by
  by_cases hz : r = 0
  · simp only [hz,div_zero,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_mul,le_refl]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hh := pow_le_pow_left₀ (abs_nonneg F) hF 2
  rw [sq_abs] at hh
  apply (div_le_iff₀ hrp).2
  nlinarith only [hh]

end CriticalCollapse.Ria279
