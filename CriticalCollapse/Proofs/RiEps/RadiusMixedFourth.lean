module

public import CriticalCollapse.Proofs.RiEps.RadiusPureFourth
public import CriticalCollapse.Proofs.RiEps.LapseCommutation

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): the frozen
mixed second derivative product rule, requiring only finite C2 fields. -/
theorem partialUV_product
    {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (fun q => f q*g q)) p =
      partialU D (partialV D f) p*g p+partialV D f p*partialU D g p+
      partialU D f p*partialV D g p+f p*partialU D (partialV D g) p := by
  have df := (hf.differentiableOn (by norm_num)) p hp
  have dg := (hg.differentiableOn (by norm_num)) p hp
  have dfv := differentiableWithinAt_partialV hf hD hp
  have dgv := differentiableWithinAt_partialV hg hD hp
  have he : EqOn (partialV D (fun q => f q*g q))
      (fun q => partialV D f q*g q+f q*partialV D g q) D :=
    fun q hq => partialV_mul (hD q hq)
      ((hf.differentiableOn (by norm_num)) q hq) ((hg.differentiableOn (by norm_num)) q hq)
  rw [partialU_congr he hp,partialU_add
    (f := fun q => partialV D f q*g q) (g := fun q => f q*partialV D g q)
    (hD p hp) (dfv.mul dg) (df.mul dgv),
    partialU_mul (f := partialV D f) (g := g) (hD p hp) dfv dg,
    partialU_mul (f := f) (g := partialV D g) (hD p hp) df dgv]
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): all three
mixed fourth-radius identities follow from the primitive radius equation.
The statement includes the outgoing transport reading of r_uuu;
all commutations hold on the closed carrier at finite C4 regularity. -/
theorem radius_mixedFourth_equations
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    (partialU D (partialU D (partialU D (partialV D r))) p =
      (Lambda/2)*(r p*partialU D (partialU D O) p+
        2*partialU D r p*partialU D O p+O p*partialU D (partialU D r) p)) ∧
    (partialV D (partialU D (partialU D (partialU D r))) p =
      (Lambda/2)*(r p*partialU D (partialU D O) p+
        2*partialU D r p*partialU D O p+O p*partialU D (partialU D r) p)) ∧
    (partialU D (partialU D (partialV D (partialV D r))) p =
      (Lambda/2)*(r p*partialU D (partialV D O) p+
        partialV D r p*partialU D O p+partialU D r p*partialV D O p+
        O p*partialU D (partialV D r) p)) ∧
    (partialU D (partialV D (partialV D (partialV D r))) p =
      (Lambda/2)*(r p*partialV D (partialV D O) p+
        2*partialV D r p*partialV D O p+O p*partialV D (partialV D r) p)) := by
  have hO2 : ContDiffOn ℝ 2 O D := hs.2.2.1.of_le (by norm_num)
  have hr4 : ContDiffOn ℝ 4 r D := hs.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hr4.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr4.of_le (by norm_num)
  have hrU3 : ContDiffOn ℝ 3 (partialU D r) D := contDiffOn_partialU hr4 hs.2.1
  have hrUU2 : ContDiffOn ℝ 2 (partialU D (partialU D r)) D := contDiffOn_partialU hrU3 hs.2.1
  have hrV3 : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hr4 hs.2.1
  have hrVV2 : ContDiffOn ℝ 2 (partialV D (partialV D r)) D := contDiffOn_partialV hrV3 hs.2.1
  have he : EqOn (partialU D (partialV D r)) (fun q => O q*((Lambda/2)*r q)) D := by
    intro q hq
    have H := (hs.2.2.2.2.2.2 q hq).2.1
    linarith only [H]
  have hCr2 : ContDiffOn ℝ 2 (fun q => (Lambda/2)*r q) D := contDiffOn_const.mul hr2
  have hC1 (q : ℝ × ℝ) (hq : q ∈ D) :
      partialU D (fun q => (Lambda/2)*r q) q = (Lambda/2)*partialU D r q :=
    GT03.partialU_const_mul (Lambda/2) (hs.2.1 q hq) ((hr2.differentiableOn (by norm_num)) q hq)
  have hC2 : partialU D (partialU D (fun q => (Lambda/2)*r q)) p =
      (Lambda/2)*partialU D (partialU D r) p := by
    rw [partialU_congr hC1 hp,GT03.partialU_const_mul (Lambda/2) (hs.2.1 p hp)
      (differentiableWithinAt_partialU hr2 hs.2.1 hp)]
  have hV1 (q : ℝ × ℝ) (hq : q ∈ D) :
      partialV D (fun q => (Lambda/2)*r q) q = (Lambda/2)*partialV D r q :=
    GT03.partialV_const_mul (Lambda/2) (hs.2.1 q hq) ((hr2.differentiableOn (by norm_num)) q hq)
  have hUV : partialU D (partialV D (fun q => (Lambda/2)*r q)) p =
      (Lambda/2)*partialU D (partialV D r) p := by
    rw [partialU_congr hV1 hp,GT03.partialU_const_mul (Lambda/2) (hs.2.1 p hp)
      (differentiableWithinAt_partialV hr2 hs.2.1 hp)]
  have hVV : partialV D (partialV D (fun q => (Lambda/2)*r q)) p =
      (Lambda/2)*partialV D (partialV D r) p := by
    rw [partialV_congr hV1 hp,GT03.partialV_const_mul (Lambda/2) (hs.2.1 p hp)
      (differentiableWithinAt_partialV hr2 hs.2.1 hp)]
  have hU (q : ℝ × ℝ) (hq : q ∈ D) := partialU_congr he hq
  have hV (q : ℝ × ℝ) (hq : q ∈ D) := partialV_congr he hq
  have hU3 : partialU D (partialU D (partialU D (partialV D r))) p =
      (Lambda/2)*(r p*partialU D (partialU D O) p+
        2*partialU D r p*partialU D O p+O p*partialU D (partialU D r) p) := by
    rw [partialU_congr hU hp,partialU_secondProduct hs.2.1 hO2 hCr2 hp,hC1 p hp,hC2]
    ring
  refine ⟨hU3,?_,?_,?_⟩
  · have hswap : EqOn (partialV D (partialU D (partialU D r)))
        (partialU D (partialU D (partialV D r))) D := by
      intro q hq
      have h0 : EqOn (partialV D (partialU D r)) (partialU D (partialV D r)) D :=
        fun z hz => (partialU_partialV_comm hr2 hs.2.1 hz (hclosure hz)).symm
      exact (partialU_partialV_comm (hrU3.of_le (by norm_num)) hs.2.1 hq (hclosure hq)).symm.trans
        (partialU_congr h0 hq)
    rw [← partialU_partialV_comm hrUU2 hs.2.1 hp (hclosure hp),partialU_congr hswap hp]
    exact hU3
  · have hswap : EqOn (partialU D (partialV D (partialV D r)))
        (partialV D (partialU D (partialV D r))) D :=
      fun q hq => partialU_partialV_comm (hrV3.of_le (by norm_num)) hs.2.1 hq (hclosure hq)
    rw [partialU_congr hswap hp,partialU_congr hV hp,partialUV_product hs.2.1 hO2 hCr2 hp,
      hC1 p hp,hV1 p hp,hUV]
    ring
  · have hswap1 : partialU D (partialV D (partialV D (partialV D r))) p =
        partialV D (partialU D (partialV D (partialV D r))) p :=
      partialU_partialV_comm hrVV2 hs.2.1 hp (hclosure hp)
    have hswap2 : EqOn (partialU D (partialV D (partialV D r)))
        (partialV D (partialU D (partialV D r))) D :=
      fun q hq => partialU_partialV_comm (hrV3.of_le (by norm_num)) hs.2.1 hq (hclosure hq)
    rw [hswap1,partialV_congr hswap2 hp,partialV_congr hV hp,
      Ria279.ribF2_secondProduct hs.2.1 hO2 hCr2 hp,hV1 p hp,hVV]
    ring

end CriticalCollapse.RiEps
