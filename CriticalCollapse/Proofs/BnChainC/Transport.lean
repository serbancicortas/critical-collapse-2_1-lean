module

public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri
public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.Ode2.BN08Transport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set DoubleNull

/-- Graph node BNC-08#steps-1-3, the commuted scalar equation
(corrected by the graph's factor 2):
differentiating the undivided frozen equation gives a linear term
with coefficient -r_xi/(2r) and only already lower-order sources.
The equality uses precisely C³ regularity, including closed edges. -/
theorem bnc08_scalar_transport_identity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ}
    (hp : p ∈ D) (hrp : r p ≠ 0) :
    partialU D (partialU D (partialV D φ)) p =
      -(partialV D r p/(2*r p))*partialU D (partialU D φ) p -
      (partialU D (partialU D r) p*partialV D φ p+
        3*partialU D r p*partialU D (partialV D φ) p+
        partialU D (partialV D r) p*partialU D φ p)/(2*r p) := by
  have hD := hs.2.1
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 3 φ D := hs.2.2.2.2.1
  have dr := hr.differentiableOn (by norm_num) p hp
  have dru := (contDiffOn_partialU (n := 1) hr hD).differentiableOn one_ne_zero p hp
  have drv := (contDiffOn_partialV (n := 1) hr hD).differentiableOn one_ne_zero p hp
  have dpu := (contDiffOn_partialU (n := 2) hφ hD).differentiableOn (by norm_num) p hp
  have dpv := (contDiffOn_partialV (n := 2) hφ hD).differentiableOn (by norm_num) p hp
  have dg := (contDiffOn_partialU (n := 1)
    (contDiffOn_partialV (n := 2) hφ hD) hD).differentiableOn one_ne_zero p hp
  have he : EqOn (fun q => 2*r q*partialU D (partialV D φ) q)
      (fun q => -(partialU D r q*partialV D φ q)-partialV D r q*partialU D φ q) D :=
    fun q hq => (hs.2.2.2.2.2.2 q hq).1
  have hd := partialU_congr he hp
  have hleft : partialU D (fun q => 2*r q*partialU D (partialV D φ) q) p =
      2*partialU D r p*partialU D (partialV D φ) p+
      2*r p*partialU D (partialU D (partialV D φ)) p := by
    rw [partialU_mul (f := fun q => 2*r q) (g := partialU D (partialV D φ))
      (hD p hp) (dr.const_mul 2) dg]
    have hc : partialU D (fun q => 2*r q) p = 2*partialU D r p := by
      simp [partialU,fderivWithin_const_mul (hD p hp) dr 2]
    rw [hc]
  have hright : partialU D
      (fun q => -(partialU D r q*partialV D φ q)-partialV D r q*partialU D φ q) p =
      -(partialU D (partialU D r) p*partialV D φ p+
        partialU D r p*partialU D (partialV D φ) p)-
      (partialU D (partialV D r) p*partialU D φ p+
        partialV D r p*partialU D (partialU D φ) p) := by
    rw [partialU_sub (f := fun q => -(partialU D r q*partialV D φ q))
      (g := fun q => partialV D r q*partialU D φ q)
      (hD p hp) ((dru.fun_mul dpv).neg) (drv.fun_mul dpu)]
    have hn : partialU D (fun q => -(partialU D r q*partialV D φ q)) p =
        -partialU D (fun q => partialU D r q*partialV D φ q) p := by
      simp [partialU,fderivWithin_fun_neg (hD p hp)]
    rw [hn,partialU_mul (f := partialU D r) (g := partialV D φ) (hD p hp) dru dpv,
      partialU_mul (f := partialV D r) (g := partialU D φ) (hD p hp) drv dpu]
  rw [hleft,hright] at hd
  field_simp [hrp]
  linear_combination hd

/-- Graph node BNC-08#steps-1-3, step 1
: differentiating Ray u gives the actual
third within-domain radius derivative. No third scalar derivative
or additional mixed-derivative premise is required. -/
theorem bnc08_radius_third {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialU D r)) p =
      partialU D (partialU D (fun q => Real.log (Ω q))) p * partialU D r p +
      partialU D (fun q => Real.log (Ω q)) p * partialU D (partialU D r) p -
      partialU D r p * (partialU D φ p)^2 -
      2*r p*partialU D φ p*partialU D (partialU D φ) p := by
  have hD := hs.2.1
  have hr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hw : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.of_le (by norm_num)).log
      (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have dr := hr.differentiableOn (by norm_num) p hp
  have dru := (contDiffOn_partialU (n := 2) hr hD).differentiableOn (by norm_num) p hp
  have dwu := (contDiffOn_partialU (n := 1) hw hD).differentiableOn one_ne_zero p hp
  have dpu := (contDiffOn_partialU (n := 1) hφ hD).differentiableOn one_ne_zero p hp
  have he : EqOn (partialU D (partialU D r))
      (fun q => partialU D (fun z => Real.log (Ω z)) q*partialU D r q-
        r q*(partialU D φ q)^2) D :=
    fun q hq => (GtMisc.gt22_pureRadius_equations hs hq).1
  rw [partialU_congr he hp,
    partialU_sub (f := fun q => partialU D (fun z => Real.log (Ω z)) q * partialU D r q)
      (g := fun q => r q * (partialU D φ q)^2) (hD p hp)
      (dwu.fun_mul dru) (dr.fun_mul (dpu.pow 2)),
    partialU_mul (f := partialU D (fun z => Real.log (Ω z)))
      (g := partialU D r) (hD p hp) dwu dru,
    partialU_mul (f := r) (g := fun q => (partialU D φ q)^2) (hD p hp) dr (dpu.pow 2), partialU_sq (hD p hp) dpu]
  ring

/-- Graph node BNC-08#steps-1-3, radius estimates
: the two Ray u identities give polynomial
bounds for the pure second and third radius derivatives. The scalar
second derivative and lapse second derivative are the orders produced
by steps 2–3, so the inequality does not assume a third-order bound. -/
theorem bnc08_radius_bounds {Λ C : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hC : 0 ≤ C) (hr : |r p| ≤ C) (hru : |partialU D r p| ≤ C)
    (hpu : |partialU D φ p| ≤ C)
    (hwu : |partialU D (fun q => Real.log (Ω q)) p| ≤ C)
    (hpuu : |partialU D (partialU D φ) p| ≤ C)
    (hwuu : |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ C) :
    |partialU D (partialU D r) p| ≤ C^2+C^3 ∧
      |partialU D (partialU D (partialU D r)) p| ≤ C^2+4*C^3+C^4 := by
  have htwo : |partialU D (partialU D r) p| ≤ C^2+C^3 := by
    rw [(GtMisc.gt22_pureRadius_equations hs hp).1]
    calc
      _ ≤ |partialU D (fun q => Real.log (Ω q)) p*partialU D r p| +
          |r p*(partialU D φ p)^2| := abs_sub _ _
      _ = |partialU D (fun q => Real.log (Ω q)) p| * |partialU D r p| +
          |r p| * |partialU D φ p|^2 := by
            rw [abs_mul, abs_mul, abs_pow]
      _ ≤ C*C+C*C^2 := by gcongr
      _ = C^2+C^3 := by ring
  refine ⟨htwo, ?_⟩
  rw [bnc08_radius_third hs hp]
  calc
    _ ≤ |partialU D (partialU D (fun q => Real.log (Ω q))) p| *|partialU D r p| +
        |partialU D (fun q => Real.log (Ω q)) p| *|partialU D (partialU D r) p| +
        |partialU D r p| *|partialU D φ p|^2+
        2*|r p| *|partialU D φ p| *|partialU D (partialU D φ) p| := by
      calc
        _ ≤ |partialU D (partialU D (fun q => Real.log (Ω q))) p*partialU D r p+
              partialU D (fun q => Real.log (Ω q)) p*partialU D (partialU D r) p-
              partialU D r p*(partialU D φ p)^2| +
            |2*r p*partialU D φ p*partialU D (partialU D φ) p| := abs_sub _ _
        _ ≤ _ := by
          grw [abs_sub, abs_add_le]
          norm_num [abs_mul, abs_pow]
    _ ≤ C*C+C*(C^2+C^3)+C*C^2+2*C*C*C := by gcongr
    _ = C^2+4*C^3+C^4 := by ring

/-- Graph nodes BNC-08#steps-1-3 and BNC-08#step-4,
the common Gronwall step:
bounded coefficients, sources and initial values yield one bound
on every segment of the same bounded length. -/
theorem bnc08_transport_bound {a b L A K B : ℝ} {y α β : ℝ → ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : b-a ≤ L)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (α t*y t+β t) (Icc a b) t)
    (hα : ∀ t ∈ Icc a b, |α t| ≤ K)
    (hβ : ∀ t ∈ Icc a b, |β t| ≤ B) (hinit : |y a| ≤ A) :
    ∀ t ∈ Icc a b, |y t| ≤ gronwallBound A K B L := by
  have hc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hd : ∀ t ∈ Ico a b, HasDerivWithinAt y (α t*y t+β t) (Ici t) t := by
    intro t ht
    exact (hy t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1,ht.2⟩)
  have hb : ∀ t ∈ Ico a b, ‖α t*y t+β t‖ ≤ K*‖y t‖+B := by
    intro t ht
    have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
    simp only [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr <;> first | exact hα t ht' | exact hβ t ht')
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (by simpa only [Real.norm_eq_abs] using hinit) hb
  intro t ht
  exact (show |y t| ≤ gronwallBound A K B (t-a) by
    simpa only [Real.norm_eq_abs] using hg t ht).trans
      (gronwallBound_mono hA hB hK (by linarith [ht.2]))

/-- Graph node BNC-08#step-5, integration step
: a bound on the third lapse jet
on C_epsilon and a bound on its u-transport source give a bound
on the entire backward segment, including its two closed endpoints. -/
theorem bnc08_lapse_integration {a b L A B : ℝ} {y source : ℝ → ℝ}
    (hB : 0 ≤ B) (hL : b-a ≤ L) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (source t) (Icc a b) t)
    (hsource : ∀ t ∈ Icc a b, |source t| ≤ B) (hinit : |y b| ≤ A) :
    ∀ t ∈ Icc a b, |y t| ≤ A+B*L := by
  intro t ht
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hy
    (by simpa only [Real.norm_eq_abs] using hsource) (convex_Icc a b)
    (show b ∈ Icc a b from ⟨hab,le_rfl⟩) ht
  simp only [Real.norm_eq_abs] at he
  have hdist : |t-b| ≤ L := by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
  calc
    |y t| ≤ |y t-y b| +|y b| := by simpa using abs_add_le (y t-y b) (y b)
    _ ≤ B*|t-b| +A := add_le_add he hinit
    _ ≤ A+B*L := by nlinarith

end CriticalCollapse.BnChainC
