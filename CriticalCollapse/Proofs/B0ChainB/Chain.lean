module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.B0ChainB.GaugeReparam
public import CriticalCollapse.Proofs.B0ChainB.Maximality
public import CriticalCollapse.Proofs.B0x287.ClassGauge

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem
open scoped ContDiff

/-- The source scalar datum,. The inverse is
on the single fixed background cone, so smaller cutoffs restrict this function. -/
noncomputable def initialScalar (n : ℕ) (uIn V0 : ℝ) (r φ : ℝ × ℝ → ℝ)
    (ρ : ℝ) : ℝ :=
  φ (uIn, Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))

section

variable {n : ℕ} {Λ κ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
variable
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
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hB0SOL hB0EXTPOS

/-- Graph node B0-RPOS: derive the full
positivity conclusion from SOL and EXTPOS; landed MONO is applied internally
on these same fields in the actual paper chart. -/
theorem b0Rpos_fromSolution_of_inputs (hV0 : 0 < V0) :
    (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
    ∀ p ∈ regionExt uIn V0,
      r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2 := by
  exact b0Rpos_of_inputs hV0 hB0SOL
    (b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0SOL) hB0EXTPOS hn

/-- Graph node B0-GAUGE#F-f-diffeo:
the complete source conclusion, with MONO discharged internally. -/
theorem b0GaugeFf_fromSolution_of_inputs (hV0 : 0 < V0) :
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
  exact b0GaugeFfDiffeo_of_inputs huIn hV0 hB0SOL
    (b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0SOL) hB0EXTPOS hn

include hVflat

/-- Graph node B0-GAUGE: all four source
clauses, including normalization and both endpoint limits from parts (a),(b).
The three step conclusions are constructed internally. -/
theorem b0Gauge_fromSolution_of_inputs :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Ψ := gaugePsi n uIn r
    let Vin := b0VGamma n uIn
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    (IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0)) (Icc Vin V0) (F '' Icc Vin V0) ∧ F Vin = 0) ∧
    ((∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
      (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
      derivWithin f (Ico uIn 0) uIn = 1 ∧
      Tendsto f (𝓝[<] 0) (𝓝 vStar) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) ∧
    (0 < vStar ∧ vStar < 2 * rIn ∧
      Ψ '' b0P n uIn Vflat = D ∧
      Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
      Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) := by
  intro F f Ψ Vin vStar rIn D
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS (hVflat.1.trans_le hVflat.2)
  have hImg := b0GaugePsiImage_of_inputs huIn hVflat hFF (by omega)
  have hRP := b0Rpos_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS (hVflat.1.trans_le hVflat.2)
  have hFld := b0GaugeModelFields_of_inputs hn huIn hVflat hB0SOL hFF hRP
  obtain ⟨hF,hf,hI,hM⟩ := B0x287.b0Gauge_of_inputs huIn hVflat hFF hImg hFld
  exact ⟨⟨hF,hFF.2.2.1⟩,⟨hf,hFF.2.2.2.2.1,hFF.2.2.2.2.2.1,
    hFF.2.2.2.2.2.2.1,hFF.2.2.2.2.2.2.2⟩,hI,hM⟩

omit hVflat

/-- Graph node B0-BLOWUP: the exact centre
formula and its limit for the same selected scalar, with all chart inversions
proved from the source coordinate construction. -/
theorem b0Blowup_fromSolution_of_inputs (hV0 : 0 < V0) :
    let f := gaugef n uIn r
    let fi := Function.invFunOn f (Ico uIn 0)
    let vStar := gaugeF uIn r 0
    (∀ s ∈ Ico 0 vStar,
      gaugeScalar n uIn V0 r φ (s,s) = -b0c n * Real.log (-fi s)) ∧
    Tendsto (fun s => gaugeScalar n uIn V0 r φ (s,s)) (𝓝[<] vStar) atTop := by
  intro f fi vStar
  have hVflat : V0 ∈ Ioc 0 V0 := ⟨hV0,le_rfl⟩
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS
    (hVflat.1.trans_le hVflat.2)
  obtain ⟨hF,hfAll,hvs,_⟩ := gaugeDiffeos_of_inputs huIn hVflat hFF
  have hf := hfAll 1 le_rfl
  have hcentre : ∀ u ∈ Ico uIn 0,
      (fun p : ℝ × ℝ => φ (toUV n p)) (u,u) = -b0c n * Real.log (-u) :=
    fun u hu => (hB0SOL.2.2 u hu).2.2.1
  have hraw := b0Blowup_fromDiffeomorphism huIn hvs (b0Par_c_pos n hn) hf (φ := fun p => φ (toUV n p)) hcentre
  have hEq : ∀ s ∈ Ico 0 vStar,
      gaugeScalar n uIn V0 r φ (s,s) = φ (toUV n (fi s,fi s)) := by
    intro s hs
    have hu := hf.mapsTo_inv hs
    have hΓ : b0VGamma n (fi s) ∈ Icc (b0VGamma n uIn) V0 :=
      ⟨(b0Vchart_le_iff (by omega) huIn hu.2).2 hu.1,
        (b0Vchart_neg (n := n) hu.2).le.trans (hVflat.1.le.trans hVflat.2)⟩
    have hfg : gaugeF uIn r (b0VGamma n (fi s)) = s := hf.rightInvOn hs
    have hFi : Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) s =
        b0VGamma n (fi s) :=
      (congrArg (Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0)) hfg).symm.trans
        (hF.leftInvOn hΓ)
    change φ (fi s,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) s) = _
    rw [hFi]
    rfl
  refine ⟨fun s hs => (hEq s hs).trans (hraw.1 s hs),hraw.2.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hvs] with s hs
  exact (hEq s ⟨hs.1.le,hs.2⟩).symm

include hVflat

/-- Graph node B0-DEV: verify every sealed
development clause, including the equations and the centre Hawking mass.
The scalar datum is the source inverse-radius formula on the fixed background. -/
theorem b0Dev_fromSolution_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
      (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r) (gaugeScalar n uIn V0 r φ) := by
  intro rIn D
  have hV0 := hVflat.1.trans_le hVflat.2
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS hV0
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  obtain ⟨hR,hr,hφ,hΩ⟩ := gaugeReparam_of_inputs huIn hVflat hFF hn
  have hsub : b0P n uIn Vflat ⊆ b0P n uIn V0 :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hVflat.2⟩
  have hP := CovRootA.uniqueDiffOn_b0P hn (uIn := uIn) hVflat.1
  have hsrc := Model2.isDoubleNullSolution_mono hB0SOL.1 hsub hP
  have hsol := (isDoubleNullSolution_reparam_iff hR hr hφ hΩ).2 hsrc
  have hvs : 0 < gaugeF uIn r 0 := hG.2.2.1.1
  have hrIn : 0 < rIn := by
    have hh := hG.2.2.1.2.1
    change gaugeF uIn r 0 < 2 * rIn at hh
    linarith
  have hcone : initialCone rIn ⊆ D := by
    intro p hp
    refine ⟨⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩,?_⟩
    change p.1 < gaugeF uIn r 0
    rw [hp.1]
    exact hvs
  have hfi0 : Function.invFunOn (gaugef n uIn r) (Ico uIn 0) 0 = uIn := by
    have hh := (hG.2.1.1 1 le_rfl).leftInvOn (show uIn ∈ Ico uIn 0 from ⟨le_rfl,huIn⟩)
    have hz : gaugef n uIn r uIn = 0 := hFF.2.2.1
    rwa [hz] at hh
  refine ⟨hrIn,inter_subset_left,?_,?_,hcone,hsol,hG.2.2.2.2.2.2.2,?_,?_⟩
  · exact ⟨{p : ℝ × ℝ | p.1 < gaugeF uIn r 0},
      isOpen_lt continuous_fst continuous_const,inter_comm _ _⟩
  · intro p hp q hq hqu _
    exact ⟨hq,hqu.trans_lt hp.2⟩
  · intro p hp hpΓ
    have hImgΓ := hG.2.2.1.2.2.2.2.1
    obtain ⟨q,hq,hqp⟩ := hImgΓ.symm ▸ (show p ∈ centerLine ∩ D from ⟨hpΓ,hp⟩)
    have hqP : q ∈ b0P n uIn Vflat :=
      ⟨hq.1,hq.2.1,hq.2.2.ge,by rw [hq.2.2]; exact (b0Vchart_neg hq.2.1).le.trans hVflat.1.le⟩
    have hqEq : q = (q.1,b0VGamma n q.1) := Prod.ext rfl hq.2.2
    have hM0 := (hB0SOL.2.2 q.1 ⟨hq.1,hq.2.1⟩).2.1
    rw [← hqEq] at hM0
    have hd := hB0SOL.1.2.2.2.1.differentiableOn (by norm_num) q (hsub hqP)
    have hU := Model2.partialU_subset hsub hP hqP hd
    have hV := Model2.partialV_subset hsub hP hqP hd
    have hM : hawkingMass Λ (b0P n uIn Vflat) Ω2 r q = 0 := by
      simpa only [hawkingMass,hU,hV] using hM0
    have hm := (hawkingMass_sign_reparam hR hr hφ hΩ hsrc hqP).1
    change hawkingMass Λ D (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
      (gaugePsi n uIn r q) = _ at hm
    rw [hqp] at hm
    exact hm.trans hM
  · intro p hp
    refine ⟨?_,?_⟩
    · have hh := hG.2.2.2.2.2.2.1 p.2 ⟨hp.2.1,hp.2.2⟩
      change gaugeRadius n uIn V0 r (p.1,p.2) = p.2 / 2
      rw [hp.1]
      exact hh
    · change φ (Function.invFunOn (gaugef n uIn r) (Ico uIn 0) p.1,
        Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) p.2) = _
      rw [hp.1,hfi0]
      simp only [initialScalar,mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]

/-- Graph node B0-MAX: the full no-proper-
extension conclusion. Centre blowup and the complete gauge construction are
proved internally for these same fields. -/
theorem b0Max_fromSolution_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' → D ⊆ D' →
      EqOn (gaugeLapse n uIn V0 Ω2 r) Ω' D →
      EqOn (gaugeRadius n uIn V0 r) r' D →
      EqOn (gaugeScalar n uIn V0 r φ) φ' D → D' = D := by
  intro rIn D D' Ω' r' φ' hdev hsub _ _ hφ
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  exact b0Max_centreContradiction hG.2.2.1.1
    (b0Blowup_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS (hVflat.1.trans_le hVflat.2)).2 hdev hsub hφ

/-- Graph node B0-ALLMAX: every maximal
C3 development equals the explicit one on its domain and in all three fields.
DEV and MAX are both discharged internally from the selected background. -/
theorem b0Allmax_fromSolution_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' →
      D' = D ∧ EqOn Ω' (gaugeLapse n uIn V0 Ω2 r) D ∧
      EqOn r' (gaugeRadius n uIn V0 r) D ∧ EqOn φ' (gaugeScalar n uIn V0 r φ) D :=
  b0Allmax_of_inputs (b0Dev_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS)
    (b0Max_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS)

end

end CriticalCollapse.B0ChainB
