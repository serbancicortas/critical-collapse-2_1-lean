module

public import CriticalCollapse.Proofs.Ria279.F2Products
public import CriticalCollapse.Proofs.Ria279.C3LapsePointwiseFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node RIB-C3LAPSE, mixed third derivative ordering
(RI-GAPS-B L330–333): within-domain Schwarz puts the two outgoing
partials of an incoming partial into manuscript order. -/
theorem ribC3lapse_thirdCommute {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (partialU D f)) p = partialU D (partialV D (partialV D f)) p := by
  have he : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D := by
    intro q hq
    exact (partialU_partialV_comm (hf.of_le (by norm_num)) hD hq (hcl q hq)).symm
  rw [partialV_congr he hp]
  exact (partialU_partialV_comm (contDiffOn_partialV (n := 2) hf hD) hD hp (hcl p hp)).symm

/-- Graph node RIB-C3LAPSE, exact six-term expansion of the twice
outgoing-differentiated scalar product difference (RI-GAPS-B L330–333). -/
theorem ribC3lapse_product_second {D : Set (ℝ × ℝ)} {φ g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hφ : ContDiffOn ℝ 3 φ D) (hg : ContDiffOn ℝ 3 g D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => partialU D φ q*partialV D φ q-partialU D g q*partialV D g q)) p =
      (partialU D (partialV D (partialV D φ)) p-partialU D (partialV D (partialV D g)) p)*partialV D φ p+
      partialU D (partialV D (partialV D g)) p*(partialV D φ p-partialV D g p)+
      2*(partialU D (partialV D φ) p-partialU D (partialV D g) p)*partialV D (partialV D φ) p+
      2*partialU D (partialV D g) p*(partialV D (partialV D φ) p-partialV D (partialV D g) p)+
      (partialU D φ p-partialU D g p)*partialV D (partialV D (partialV D φ)) p+
      partialU D g p*(partialV D (partialV D (partialV D φ)) p-partialV D (partialV D (partialV D g)) p) := by
  have hφu := contDiffOn_partialU (n := 2) hφ hD
  have hφv := contDiffOn_partialV (n := 2) hφ hD
  have hgu := contDiffOn_partialU (n := 2) hg hD
  have hgv := contDiffOn_partialV (n := 2) hg hD
  have es := ribLapse2_second_sub hD (hφu.mul hφv) (hgu.mul hgv) hp
  have ep := ribF2_secondProduct hD hφu hφv hp
  have eg := ribF2_secondProduct hD hgu hgv hp
  rw [es,ep,eg,ribC3lapse_thirdCommute hD hφ hcl hp,ribC3lapse_thirdCommute hD hg hcl hp,
    ← partialU_partialV_comm (hφ.of_le (by norm_num)) hD hp (hcl p hp),
    ← partialU_partialV_comm (hg.of_le (by norm_num)) hD hp (hcl p hp)]
  exact ribC3lapse_product_algebra _ _ _ _ _ _ _ _ _ _ _ _

/-- Graph node RIB-C3LAPSE, exact second partial of a constant multiple
(RI-GAPS-B L330–333). -/
theorem ribC3lapse_second_constmul {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (a : ℝ) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => a*f q)) p = a*partialV D (partialV D f) p := by
  have he : EqOn (partialV D (fun q => a*f q)) (fun q => a*partialV D f q) D := by
    intro q hq
    exact GT03.partialV_const_mul a (hD q hq) (hf.differentiableOn (by norm_num) q hq)
  rw [partialV_congr he hp,GT03.partialV_const_mul a (hD p hp) (differentiableWithinAt_partialV hf hD hp)]

/-- Graph node RIB-C3LAPSE, third outgoing derivative subtraction
(RI-GAPS-B L330–333). -/
theorem ribC3lapse_third_sub {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (partialV D (fun q => f q-g q))) p =
      partialV D (partialV D (partialV D f)) p-partialV D (partialV D (partialV D g)) p := by
  have he : EqOn (partialV D (partialV D (fun q => f q-g q)))
      (fun q => partialV D (partialV D f) q-partialV D (partialV D g) q) D :=
    fun q hq => ribLapse2_second_sub hD (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) hq
  rw [partialV_congr he hp,partialV_sub (hD p hp)
    (differentiableWithinAt_partialV (contDiffOn_partialV (n := 2) hf hD) hD hp)
    (differentiableWithinAt_partialV (contDiffOn_partialV (n := 2) hg hD) hD hp)]

/-- Graph node RIB-C3LAPSE, B24 exact wave-source identity
(RI-GAPS-B L330–333): the twice differentiated lapse wave source is
minus the scalar-product difference plus the crude second lapse term. -/
theorem ribC3lapse_waveSecond {D : Set (ℝ × ℝ)} {Ω φ g Q : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 2 Ω D)
    (hφ : ContDiffOn ℝ 3 φ D) (hg : ContDiffOn ℝ 3 g D)
    (he : EqOn Q (fun q => (Λ/2)*Ω q-(partialU D φ q*partialV D φ q-partialU D g q*partialV D g q)) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D Q) p =
      -partialV D (partialV D (fun q => partialU D φ q*partialV D φ q-partialU D g q*partialV D g q)) p+
        (Λ/2)*partialV D (partialV D Ω) p := by
  have hφu := contDiffOn_partialU (n := 2) hφ hD
  have hφv := contDiffOn_partialV (n := 2) hφ hD
  have hgu := contDiffOn_partialU (n := 2) hg hD
  have hgv := contDiffOn_partialV (n := 2) hg hD
  have hprod := (hφu.mul hφv).sub (hgu.mul hgv)
  have heV : EqOn (partialV D Q)
      (partialV D (fun q => (Λ/2)*Ω q-(partialU D φ q*partialV D φ q-partialU D g q*partialV D g q))) D :=
    fun q hq => partialV_congr he hq
  have hc : ContDiffOn ℝ 2 (fun q => (Λ/2)*Ω q) D := contDiffOn_const.mul hΩ
  have es := ribLapse2_second_sub hD hc hprod hp
  rw [partialV_congr heV hp,es,ribC3lapse_second_constmul (Λ/2) hD hΩ hp]
  ring

end CriticalCollapse.Ria279
