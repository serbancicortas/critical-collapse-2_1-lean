module

public import CriticalCollapse.Proofs.LocRi191.Integrated
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.GarfProv.Solves
public import CriticalCollapse.Proofs.LocexRi184.Scaling

@[expose] public section
namespace CriticalCollapse.Ri211
open Set DoubleNull GarfExact

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1135):
the elementary difference of the two Raychaudhuri right hand sides has the
four source terms, with an absolute numerical constant. -/
theorem improveA2_scalar {r R p f g U : ℝ}
    (hp : 1/4 ≤ p) (hR : 0 ≤ R) (hr : 0 ≤ r) (hru : r ≤ 4*U) :
    |r*f^2/p-2*R*g^2| ≤
      32*(R*g^2*|p-1/2|+g^2*|r-R|+U*|f-g|^2+U*|g| *|f-g|) := by
  have hpp : 0 < p := by linarith only [hp]
  have hU : 0 ≤ U := by linarith only [hr,hru]
  have hinv : p⁻¹ ≤ 4 := (inv_le_comm₀ hpp (by norm_num)).2 (by linarith)
  have hcoef : r/p ≤ 16*U := by
    calc
      r/p = r*p⁻¹ := div_eq_mul_inv _ _
      _ ≤ r*4 := mul_le_mul_of_nonneg_left hinv hr
      _ ≤ 16*U := by linarith only [hru]
  have hdiff : |r/p-2*R| ≤ 4*|r-R|+8*R*|p-1/2| := by
    have he : r/p-2*R = ((r-R)-2*R*(p-1/2))/p := by field_simp; ring
    rw [he,abs_div,abs_of_pos hpp,div_eq_mul_inv]
    calc
      _ ≤ (|r-R|+|2*R*(p-1/2)|)*p⁻¹ :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) (inv_nonneg.mpr hpp.le)
      _ ≤ (|r-R|+|2*R*(p-1/2)|)*4 :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg hR]; norm_num; ring
  have he : r*f^2/p-2*R*g^2 =
      (r/p-2*R)*g^2+(r/p)*(f-g)^2+2*(r/p)*g*(f-g) := by ring
  have h1 : |(r/p-2*R)*g^2| ≤ (4*|r-R|+8*R*|p-1/2|)*g^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg g)]
    exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg g)
  have h2 : |(r/p)*(f-g)^2| ≤ 16*U*|f-g|^2 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hr hpp.le),abs_of_nonneg (sq_nonneg _),sq_abs]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have h3 : |2*(r/p)*g*(f-g)| ≤ 32*U*|g| *|f-g| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (div_nonneg hr hpp.le)]
    norm_num only [abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg (abs_nonneg g) (abs_nonneg (f-g)))]
  rw [he]
  have ht := (abs_add_le ((r/p-2*R)*g^2+(r/p)*(f-g)^2)
    (2*(r/p)*g*(f-g))).trans
    (add_le_add (abs_add_le ((r/p-2*R)*g^2) ((r/p)*(f-g)^2)) le_rfl)
  have hn1 : 0 ≤ R*g^2*|p-1/2| := by positivity
  have hn2 : 0 ≤ g^2*|r-R| := by positivity
  have hn3 : 0 ≤ U*|f-g|^2 := by positivity
  nlinarith only [ht,h1,h2,h3,hn1,hn2,hn3]

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1134–1135):
subtract the two logarithmic Raychaudhuri identities on the actual source
domain. All null derivatives use the frozen within-domain convention. -/
theorem improveA2_log_derivative {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hv : ∀ p ∈ D, partialV D r p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => Real.log (Model2.renormLapse D Ω r q)-Real.log (gamma c q)) p =
      r p*(partialV D φ p)^2/partialV D r p -
        2*radius p*(partialV D0 (phi c) p)^2 := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := contDiffOn_partialV (n := 1) hr2 hs.2.1
  have hγ : ContDiffOn ℝ 1 (Model2.renormLapse D Ω r) D :=
    (hs.2.2.1.of_le (by norm_num)).div hrv hv
  have hγ0 : ∀ q ∈ D, Model2.renormLapse D Ω r q ≠ 0 :=
    fun q hq => div_ne_zero (hs.2.2.2.2.2.1 q hq).ne' (hv q hq)
  have hlog : ContDiffOn ℝ 1 (fun q => Real.log (Model2.renormLapse D Ω r q)) D :=
    hγ.log hγ0
  have hL : ContDiffOn ℝ 1 (lapse c) D0 := (garfExact_solution c 2 (by norm_num)).2.2.1.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (gamma c) D0 := contDiffOn_const.mul hL
  have hG0 : ∀ q ∈ D0, gamma c q ≠ 0 := by
    intro q hq
    exact mul_ne_zero (by norm_num) ((garfExact_solution c 2 (by norm_num)).2.2.2.2.2.1 q hq).ne'
  have hlogG := hG.log hG0
  rw [partialV_sub (hs.2.1 p hp)
    (hlog.differentiableOn (by norm_num) p hp)
    ((hlogG.mono hD0).differentiableOn (by norm_num) p hp),
    Ident.pDvLogGamma_fst hs hp (hv p hp)]
  have eV := Model2.partialV_subset hD0 hs.2.1 hp
    (hlogG.differentiableOn (by norm_num) p (hD0 hp))
  rw [eV]
  have he : EqOn (fun q => Real.log (gamma c q))
      (fun q => Real.log (Model2.renormLapse D0 (lapse c) radius q)) D0 := by
    intro q hq
    apply congrArg Real.log
    dsimp [Model2.renormLapse,gamma]
    rw [((garfExact_radius_jet q).partials hq).2]
    ring
  rw [partialV_congr he (hD0 hp),
    Ident.pDvLogGamma_fst (garfExact_solution c 2 (by norm_num)) (hD0 hp)
      (by rw [((garfExact_radius_jet p).partials (hD0 hp)).2]; norm_num),
    ((garfExact_radius_jet p).partials (hD0 hp)).2]
  ring

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1135):
the complete pointwise estimate displayed in the source, with C=32. The
quarter lower bound and radius comparison are preliminary bootstrap outputs. -/
theorem improveA2_derivative_bound {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hv : ∀ p ∈ D, 1/4 ≤ partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 ≤ r p) (hru : r p ≤ 4*|p.1|) :
    |partialV D (fun q => Real.log (Model2.renormLapse D Ω r q)-Real.log (gamma c q)) p| ≤
      32*(radius p*(partialV D0 (phi c) p)^2*|partialV D r p-1/2|+
        (partialV D0 (phi c) p)^2*|r p-radius p|+
        |p.1| *|partialV D φ p-partialV D0 (phi c) p|^2+
        |p.1| *|partialV D0 (phi c) p| *|partialV D φ p-partialV D0 (phi c) p|) := by
  rw [improveA2_log_derivative hs hD0 (fun q hq => by linarith only [hv q hq]) hp]
  exact improveA2_scalar (hv p hp) (garfExact_radius_sign (hD0 hp)).1 hr hru

end CriticalCollapse.Ri211
