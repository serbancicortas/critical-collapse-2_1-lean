module

public import CriticalCollapse.Proofs.Ria279.C3PhiCalculusSix
public import CriticalCollapse.Proofs.Ria279.F2RegularFive
public import CriticalCollapse.Proofs.Rij276.WeightedWave

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Cont180 GarfExact Rij276

/-- Graph node RIB-C3PHI, P-G2 source assembly (RI-GAPS-B L256–264):
the actual twice outgoing derivative of the weighted wave source splits
into the three source-defined groups. This requires only H regularity. -/
theorem ribC3phi_waveGroups6 {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) (hlt : p.1 < p.2)
    (hrp : 0 < r p) :
    let f := fun q => φ q-phi c q
    let S := fun q => Real.sqrt (r q)
    let H := fun q => partialU D r q*partialV D r q/(S q)^3
    partialV D (partialV D (partialU D (partialV D (fun q => S q*f q)))) p =
      partialV D (partialV D (fun q => scalarForcing D r c q/(2*S q))) p+
      (Λ/4)*partialV D (partialV D (fun q => f q*S q*Ω q)) p+
      partialV D (partialV D (fun q => -(f q*H q)/4)) p := by
  intro f S H
  let G1 := fun q => scalarForcing D r c q/(2*S q)
  let G2 := fun q => (Λ/4)*(f q*S q*Ω q)
  let G3 := fun q => -(f q*H q)/4
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hS : ContDiffWithinAt ℝ 2 S D p := (hr2 p hp).sqrt hrp.ne'
  have hSp : S p ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have hH : ContDiffWithinAt ℝ 2 H D p :=
    (((contDiffOn_partialU (n := 2) hs.2.2.2.1 hs.2.1) p hp).mul
      ((contDiffOn_partialV (n := 2) hs.2.2.2.1 hs.2.1) p hp)).div (hS.pow 3) (pow_ne_zero 3 hSp)
  have hF := ribF2_forcing_regular (c := c) hs hD0 hp
    ((garfExact_radius_sign (hD0 hp)).2.1.mpr hlt).ne'
  have hG1 : ContDiffWithinAt ℝ 2 G1 D p := hF.div
    (contDiffWithinAt_const.mul hS) (mul_ne_zero (by norm_num) hSp)
  have hG2 : ContDiffWithinAt ℝ 2 G2 D p :=
    contDiffWithinAt_const.mul (((hf p hp).mul hS).mul (hs.2.2.1 p hp))
  have hG3 : ContDiffWithinAt ℝ 2 G3 D p := by
    have hh := ((hf p hp).mul hH).neg.div contDiffWithinAt_const (by norm_num : (4:ℝ) ≠ 0)
    exact hh
  have he : partialU D (partialV D (fun q => S q*f q)) =ᶠ[𝓝[D] p]
      (fun q => G1 q+G2 q+G3 q) := by
    have hcoord := ((continuous_fst.sub continuous_snd).continuousWithinAt (s := D) (x := p)).eventually_lt_const
      (show p.1-p.2 < 0 by linarith only [hlt])
    filter_upwards [self_mem_nhdsWithin,(hr2.continuousOn p hp).eventually_const_lt hrp,hcoord] with q hq hpos hqcoord
    change q.1-q.2 < 0 at hqcoord
    have hh := rr63aC1_weightedWave (c := c) hs hD0 hq (by linarith only [hqcoord]) hpos
    change partialU D (partialV D (fun z => S z*f z)) q = _ at hh
    rw [hh]
    dsimp only [G1,G2,G3,H,S,f]
    generalize heS : Real.sqrt (r q) = s
    have hsq : s^2 = r q := by rw [← heS]; exact Real.sq_sqrt hpos.le
    rw [← hsq]
    field_simp
    ring
  have heV : partialV D (partialU D (partialV D (fun q => S q*f q))) =ᶠ[𝓝[D] p]
      partialV D (fun q => G1 q+G2 q+G3 q) := by
    filter_upwards [he.fderivWithin (𝕜 := ℝ)] with q hq
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hq
  have ee := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (heV.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (partialU D (partialV D (fun q => S q*f q)))) p =
    partialV D (partialV D (fun q => G1 q+G2 q+G3 q)) p at ee
  rw [ee,ribC3phi_secondAdd_local6 hs.2.1 hp (hG1.add hG2) hG3,
    ribC3phi_secondAdd_local6 hs.2.1 hp hG1 hG2,
    show G2 = (fun q => (Λ/4)*(f q*S q*Ω q)) from rfl,
    ribC3phi_secondConst_local6 (Λ/4) hs.2.1 hp (((hf p hp).mul hS).mul (hs.2.2.1 p hp))]

end CriticalCollapse.Ria279
