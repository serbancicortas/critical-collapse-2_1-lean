module

public import CriticalCollapse.Proofs.H4Glue.InteriorNative
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Section4.RegionIIV
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set Filter
open scoped Topology

/-- Graph node H4-AREA#interior-smooth, endpoint identification
(H4-CHECK L44–49,271): the image of the native radius interval is
exactly the half-open area interval ending at its finite left limit.
The centre is included. This is an interval-analysis helper. -/
theorem h4Area_native_image_of_limit {R : ℝ → ℝ} {u L : ℝ}
    (hu : u < 0) (hR : ContinuousOn R (Ico u 0))
    (hm : StrictMonoOn R (Ico u 0)) (hzero : R u = 0)
    (hlim : Tendsto R (𝓝[<] 0) (𝓝 L)) :
    R '' Ico u 0 = Ico 0 L := by
  have hle : ∀ v ∈ Ico u 0, R v ≤ L := by
    intro v hv
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [Ioo_mem_nhdsLT hv.2] with t ht
    exact hm.monotoneOn hv ⟨hv.1.trans ht.1.le,ht.2⟩ ht.1.le
  ext ρ
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨?_,?_⟩
    · rw [← hzero]
      exact hm.monotoneOn ⟨le_rfl,hu⟩ hv hv.1
    · have ht : (v/2:ℝ) ∈ Ico u 0 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
      exact (hm hv ht (by linarith [hv.2])).trans_le (hle _ ht)
  · intro hρ
    have hev : ∀ᶠ v : ℝ in 𝓝[<] 0, v ∈ Ioo u 0 := Ioo_mem_nhdsLT hu
    obtain ⟨v,hv,hρv⟩ := (hev.and
      (hlim.eventually (eventually_gt_nhds hρ.2))).exists
    have hsub : Icc u v ⊆ Ico u 0 := fun t ht => ⟨ht.1,ht.2.trans_lt hv.2⟩
    have himage := (hR.mono hsub).image_Icc_of_monotoneOn hv.1.le
      (hm.monotoneOn.mono hsub)
    have hmem : ρ ∈ R '' Icc u v := by
      rw [himage,hzero]
      exact ⟨hρ.1,hρv.le⟩
    exact image_mono hsub hmem

/-- Graph node H4-AREA#interior-smooth, finite source endpoint
(H4-CHECK L44–49,271; arXiv v1 L.1301): continuity of the actual radius
on the closed Region II chart identifies the native left limit.
The open native endpoint is approached through Region II internally. -/
theorem h4Area_native_limit_from_regionII {n : ℕ} (hn : 4 ≤ n)
    {Λ c uin u : ℝ} (hΛ : Λ < 0) (hu : u ∈ Ico uin 0)
    {r rV : ℝ × ℝ → ℝ}
    (hR : ContinuousOn rV (regionIIV n c Λ uin ∪ coneC0Minus uin))
    (hchart : ∀ p ∈ regionII c Λ uin, rV (p.1,coordV n p.2) = r p) :
    Tendsto (fun v => r (u,v)) (𝓝[<] 0) (𝓝 (rV (u,0))) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (0:ℝ) < 1/(2*(n:ℝ)) := by positivity
  have hcoord : Continuous (coordV n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr he.le)).neg
  have hcoord0 : coordV n 0 = 0 := by
    simp only [coordV,abs_zero,Real.zero_rpow he.ne',neg_zero]
  have hcurve : vCurve c Λ u < 0 := by
    unfold vCurve
    have hLa : 0 < |Λ| := abs_pos.mpr hΛ.ne
    have hua : 0 < |u| := abs_pos.mpr hu.2.ne
    exact neg_neg_of_pos (by positivity)
  let P := regionIIV n c Λ uin ∪ coneC0Minus uin
  let g : ℝ → ℝ × ℝ := fun v => (u,coordV n v)
  have hcontg : Continuous g := continuous_const.prodMk hcoord
  have hg : Tendsto g (𝓝[<] 0) (𝓝 (u,0)) := by
    simpa only [g,hcoord0] using
      (hcontg.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ v : ℝ in 𝓝[<] 0, v ∈ Ioo (vCurve c Λ u) 0 :=
    Ioo_mem_nhdsLT hcurve
  have hmem : ∀ᶠ v in 𝓝[<] 0, g v ∈ P := by
    filter_upwards [hev] with v hv
    apply Or.inl
    exact ⟨(u,v),⟨hu.1,hu.2,hv.1.le,hv.2⟩,rfl⟩
  have hp : (u,0) ∈ P := Or.inr ⟨hu.1,hu.2,rfl⟩
  have ht := (hR (u,0) hp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hg,hmem⟩)
  apply ht.congr'
  filter_upwards [hev] with v hv
  exact hchart (u,v) ⟨hu.1,hu.2,hv.1.le,hv.2⟩

end CriticalCollapse.H4Glue
