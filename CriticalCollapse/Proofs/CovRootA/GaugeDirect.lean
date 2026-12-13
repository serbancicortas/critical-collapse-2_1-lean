module

public import CriticalCollapse.Proofs.CovRootA.GaugeFields
public import CriticalCollapse.Proofs.CovRootA.Chart
public import CriticalCollapse.Proofs.CovRootA.SolutionClosure

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 Elem DoubleNull
open scoped ContDiff

section

variable {n : ℕ} {Λ κ uIn V0 : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0MONO :
      ∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u', p.2) * r (toUV n (u', p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
        (p.2 - p.1) / 2 ≤ r (toUV n p))
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include huIn hV0 hB0SOL hB0MONO hB0EXTPOS in
/-- Graph node COV-GAUGE: derive the entire F/f chart conclusion directly from the
full SOL, MONO and EXTPOS conclusions. The derivative blow-up follows from the positive
exterior radial derivative and the vanishing inverse-chart Jacobian. -/
theorem gaugeFf_fromSolutionInputs (hn : 4 ≤ n) :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Vin := b0VGamma n uIn
    ContDiffOn ℝ 4 F (Icc Vin V0) ∧
    (∀ V ∈ Icc Vin V0,
      derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
        0 < derivWithin F (Icc Vin V0) V) ∧
    F Vin = 0 ∧
    (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
    (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
    derivWithin f (Ico uIn 0) uIn = 1 ∧
    Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
    Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop := by
  intro F f Vin
  let I := Ico uIn 0
  let J := Icc Vin V0
  let P := b0P n uIn V0
  let rp := fun p : ℝ × ℝ => r (toUV n p)
  let Jac := fun u : ℝ => 2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)
  have hn1 : 1 ≤ n := by omega
  have hVin : Vin < V0 := (b0Vchart_neg (n := n) huIn).trans hV0
  have hMapV : MapsTo (fun V : ℝ => (uIn,V)) J P :=
    fun V hV => ⟨le_rfl,huIn,hV.1,hV.2⟩
  have hMapU : MapsTo (fun u : ℝ => (uIn,u)) I (b0D uIn) :=
    fun u hu => ⟨le_rfl,hu.1,hu.2⟩
  have hMapΓ : MapsTo (b0VGamma n) I J := by
    intro u hu
    exact ⟨(b0Vchart_le_iff hn1 huIn hu.2).2 hu.1,
      (b0Vchart_neg hu.2).le.trans hV0.le⟩
  have hr : ContDiffOn ℝ 4 r P := hB0SOL.1.2.2.2.1
  have hrp : ∀ k : ℕ, ContDiffOn ℝ k rp (b0D uIn) :=
    fun k => (hB0SOL.2.1 k).2.1
  have hF : ContDiffOn ℝ 4 F J :=
    contDiffOn_const.mul (hr.comp (contDiffOn_const.prodMk contDiffOn_id) hMapV)
  have hFD (V : ℝ) (hV : V ∈ J) :
      derivWithin F J V = 2 * partialV P r (uIn,V) := by
    exact ((B0.hasDerivWithinAt_vslice
      (hr.differentiableOn (by norm_num) _ (hMapV hV)) hMapV).const_mul 2).derivWithin
        (uniqueDiffOn_Icc hVin V hV)
  have hf : ∀ k : ℕ, ContDiffOn ℝ k f I := by
    intro k
    exact contDiffOn_const.mul ((hrp k).comp
      (contDiffOn_const.prodMk contDiffOn_id) hMapU)
  have hfD (u : ℝ) (hu : u ∈ I) :
      derivWithin f I u = 2 * partialV (b0D uIn) rp (uIn,u) := by
    exact ((B0.hasDerivWithinAt_vslice
      ((hrp 1).differentiableOn one_ne_zero _ (hMapU hu)) hMapU).const_mul 2).derivWithin
        (uniqueDiffOn_Ico uIn 0 u hu)
  have hfd (u : ℝ) (hu : u ∈ I) : 1 ≤ derivWithin f I u := by
    rw [hfD u hu]
    have hh := (hB0MONO (uIn,u) (hMapU hu)).2.1
    linarith
  have hJac (u : ℝ) (hu : u ∈ I) : 0 < Jac u ∧
      Jac u * derivWithin f I u = 2 * partialV P r (uIn,b0VGamma n u) := by
    obtain ⟨hJ,hdγ,hJeq⟩ := centreChartJacobian hn hu.2
    have hs := B0.hasDerivWithinAt_vslice
      (hr.differentiableOn (by norm_num) _ (hMapV (hMapΓ hu))) hMapV
    have hh := ((hs.comp u hdγ.hasDerivWithinAt hMapΓ).const_mul 2).derivWithin
      (uniqueDiffOn_Ico uIn 0 u hu)
    change derivWithin f I u = 2 * (partialV P r (uIn,b0VGamma n u) *
      deriv (b0VGamma n) u) at hh
    refine ⟨hJ,?_⟩
    rw [hh]
    change Jac u * deriv (b0VGamma n) u = 1 at hJeq
    calc
      Jac u * (2 * (partialV P r (uIn,b0VGamma n u) * deriv (b0VGamma n) u)) =
          2 * partialV P r (uIn,b0VGamma n u) *
            (Jac u * deriv (b0VGamma n) u) := by ring
      _ = 2 * partialV P r (uIn,b0VGamma n u) := by rw [hJeq,mul_one]
  have hFpos (V : ℝ) (hV : V ∈ J) : 0 < derivWithin F J V := by
    rw [hFD V hV]
    by_cases hneg : V < 0
    · let u := b0vOfV n V
      have hu : u ∈ I := by
        refine ⟨?_,b0vOfV_neg hneg⟩
        apply (b0Vchart_le_iff hn1 huIn (b0vOfV_neg hneg)).1
        rw [b0Vchart_b0vOfV hn1 hneg]
        exact hV.1
      have he : b0VGamma n u = V := b0Vchart_b0vOfV hn1 hneg
      have hJ := hJac u hu
      have hh := mul_pos hJ.1 (lt_of_lt_of_le zero_lt_one (hfd u hu))
      rw [hJ.2,he] at hh
      exact hh
    · have hE : (uIn,V) ∈ regionExt uIn V0 := ⟨le_rfl,huIn,le_of_not_gt hneg,hV.2⟩
      have hsub : regionExt uIn V0 ⊆ P := fun p hp =>
        ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
      have he := Model2.partialV_subset hsub (uniqueDiffOn_regionExt hV0) hE
        (hr.differentiableOn (by norm_num) _ (hsub hE))
      have hh := hB0EXTPOS (uIn,V) hE
      rw [← he]
      exact mul_pos (by norm_num) (hh.2.trans_le hh.1)
  have hzero : F Vin = 0 := by
    have hh := (hB0SOL.2.2 uIn ⟨le_rfl,huIn⟩).1
    change 2 * r (uIn,b0VGamma n uIn) = 0
    rw [hh]; ring
  have hnorm : derivWithin f I uIn = 1 := by
    have hJ := hJac uIn ⟨le_rfl,huIn⟩
    have hh := (hB0SOL.2.2 uIn ⟨le_rfl,huIn⟩).2.2.2
    change partialV P r (uIn,b0VGamma n uIn) / Jac uIn = 1 / 2 at hh
    have hmul := (div_eq_iff hJ.1.ne').mp hh
    nlinarith [hJ.2]
  have hnR : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hγc : Continuous (b0VGamma n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hnR.le)).neg
  have hγ0 : b0VGamma n 0 = 0 := by
    change -(|(0 : ℝ)| ^ (1 / (2 * (n : ℝ)))) = 0
    rw [abs_zero,Real.zero_rpow hnR.ne',neg_zero]
  have hγlim : Tendsto (b0VGamma n) (𝓝[<] 0) (𝓝 0) := by
    simpa only [hγ0] using (hγc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ I :=
    (show ∀ᶠ u : ℝ in 𝓝[<] 0, u ∈ Ioo uIn 0 from Ioo_mem_nhdsLT huIn).mono (fun _ hu => ⟨hu.1.le,hu.2⟩)
  have hγJ : Tendsto (b0VGamma n) (𝓝[<] 0) (𝓝[J] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγlim,hmem.mono (fun _ hu => hMapΓ hu)⟩
  have hzeroJ : (0 : ℝ) ∈ J := ⟨(b0Vchart_neg (n := n) huIn).le,hV0.le⟩
  have hflim : Tendsto f (𝓝[<] 0) (𝓝 (F 0)) :=
    (hF.continuousOn 0 hzeroJ).tendsto.comp hγJ
  have hRV : ContDiffOn ℝ 3 (partialV P r) P :=
    DoubleNull.contDiffOn_partialV hr hB0SOL.1.2.1
  have hnum : Tendsto (fun u => 2 * partialV P r (uIn,b0VGamma n u))
      (𝓝[<] 0) (𝓝 (2 * partialV P r (uIn,0))) := by
    have hs : ContinuousOn (fun V => 2 * partialV P r (uIn,V)) J :=
      continuousOn_const.mul (hRV.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hMapV)
    exact (hs 0 hzeroJ).tendsto.comp hγJ
  have hE0 : (uIn,0) ∈ regionExt uIn V0 := ⟨le_rfl,huIn,le_rfl,hV0.le⟩
  have hnumPos : 0 < 2 * partialV P r (uIn,0) := by
    have hh := hFpos 0 hzeroJ
    rwa [hFD 0 hzeroJ] at hh
  have hexp : 0 < 2 * (n : ℝ) - 1 := by
    have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hJlim : Tendsto Jac (𝓝[<] 0) (𝓝 0) := by
    have hh := (hγlim.abs.rpow_const (Or.inr hexp.le)).const_mul (2 * (n : ℝ))
    simpa [Real.zero_rpow hexp.ne'] using hh
  have hJgt : Tendsto Jac (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hJlim,hmem.mono (fun _ hu => (hJac _ hu).1)⟩
  have hinv : Tendsto (fun u => (Jac u)⁻¹) (𝓝[<] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hJgt
  have hlim := hnum.pos_mul_atTop hnumPos hinv
  have hfdlim : Tendsto (derivWithin f I) (𝓝[<] 0) atTop := by
    apply hlim.congr'
    filter_upwards [hmem] with u hu
    have hh := hJac u hu
    have he : derivWithin f I u = (2 * partialV P r (uIn,b0VGamma n u)) / Jac u :=
      (eq_div_iff hh.1.ne').mpr (by simpa only [mul_comm] using hh.2)
    simpa only [div_eq_mul_inv] using he.symm
  exact ⟨hF,fun V hV => ⟨hFD V hV,hFpos V hV⟩,hzero,hf,hfd,hnorm,hflim,hfdlim⟩

end

end CriticalCollapse.CovRootA
