module

public import CriticalCollapse.Proofs.RiEps.ThirdScalarIncomingWeight

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): sharp third scalar
weight on a positive-radius characteristic rectangle. -/
theorem rieBC3_thirdScalar_weightedRectangle
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L a b l h v M C : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hrpos : ∀ p ∈ D, 0 < r p) (hab : a ≤ b) (hl : l < v) (hh : v < h)
    (hrect : Icc a b ×ˢ Icc l h ⊆ D)
    (hbv : b < v) (hv : v < 0) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hLower : ∀ t ∈ Icc a b, (v-t)/2 ≤ r (t,v))
    (hUpper : r (b,v) ≤ 4*(v-b))
    (hEnd : |partialV D (partialV D (partialV D phi)) (b,v)| ≤
      C/(Real.sqrt (-b)*Real.sqrt (-v)*(-v)^2))
    (hSource : ∀ t ∈ Icc a b,
      |partialU D (partialV D (partialV D r)) (t,v)*partialV D phi (t,v)+
        2*partialU D (partialV D r) (t,v)*partialV D (partialV D phi) (t,v)+
        partialV D (partialV D (partialV D r)) (t,v)*partialU D phi (t,v)+
        4*partialV D (partialV D r) (t,v)*partialU D (partialV D phi) (t,v)+
        5*partialV D r (t,v)*partialU D (partialV D (partialV D phi)) (t,v)| ≤ M/((-t)*(-v)^2)) :
    |partialV D (partialV D (partialV D phi)) (a,v)| ≤
      (4*C+16*M)/(Real.sqrt (-a)*Real.sqrt (-v)*(-v)^2) := by
  let S := fun q => Real.sqrt (r q)
  let F := fun q => partialU D (partialV D (partialV D r)) q*partialV D phi q+
    2*partialU D (partialV D r) q*partialV D (partialV D phi) q+
    partialV D (partialV D (partialV D r)) q*partialU D phi q+
    4*partialV D (partialV D r) q*partialU D (partialV D phi) q+
    5*partialV D r q*partialU D (partialV D (partialV D phi)) q
  let G := fun q => -F q/(2*S q)
  have hD := hs.2.1
  have hr := hs.2.2.2.1
  have hf := hs.2.2.2.2.1
  have hS : ContDiffOn ℝ 4 S D := hr.sqrt (fun q hq => (hrpos q hq).ne')
  have hvR : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hr hD
  have hvvR : ContDiffOn ℝ 2 (partialV D (partialV D r)) D := contDiffOn_partialV hvR hD
  have huvvR : ContDiffOn ℝ 1 (partialU D (partialV D (partialV D r))) D :=
    contDiffOn_partialU hvvR hD
  have huvR : ContDiffOn ℝ 2 (partialU D (partialV D r)) D := contDiffOn_partialU hvR hD
  have hvvvR : ContDiffOn ℝ 1 (partialV D (partialV D (partialV D r))) D :=
    contDiffOn_partialV hvvR hD
  have hvF : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have huF : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hf hD
  have hvvF : ContDiffOn ℝ 1 (partialV D (partialV D phi)) D := contDiffOn_partialV hvF hD
  have huvF : ContDiffOn ℝ 1 (partialU D (partialV D phi)) D := contDiffOn_partialU hvF hD
  have huvvF : ContDiffOn ℝ 0 (partialU D (partialV D (partialV D phi))) D :=
    contDiffOn_partialU hvvF hD
  have hF : ContinuousOn F D := by
    dsimp only [F]
    exact ((((huvvR.continuousOn.mul hvF.continuousOn).add
      ((continuousOn_const.mul huvR.continuousOn).mul hvvF.continuousOn)).add
        (hvvvR.continuousOn.mul huF.continuousOn)).add
          ((continuousOn_const.mul hvvR.continuousOn).mul huvF.continuousOn)).add
            ((continuousOn_const.mul hvR.continuousOn).mul huvvF.continuousOn)
  have hSpos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < S q := Real.sqrt_pos.2 (hrpos q hq)
  have hG : ContinuousOn G D :=
    hF.neg.div (continuousOn_const.mul hS.continuousOn)
      (fun q hq => mul_ne_zero (by norm_num) (hSpos q hq).ne')
  have hseg (t : ℝ) (ht : t ∈ Icc a b) : (t,v) ∈ D := hrect ⟨ht,⟨hl.le,hh.le⟩⟩
  have hb := hseg b ⟨hab,le_rfl⟩
  have sqComp (t : ℝ) (ht : t ∈ Icc a b) : Real.sqrt (v-t) ≤ 2*S (t,v) := by
    have HH := Real.sqrt_le_sqrt (show v-t ≤ 4*r (t,v) by
      linarith only [hLower t ht,hrpos _ (hseg t ht)])
    rwa [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)), show Real.sqrt (4:ℝ) = 2 by norm_num] at HH
  have sqEnd : S (b,v) ≤ 2*Real.sqrt (v-b) := by
    have HH := Real.sqrt_le_sqrt hUpper
    rwa [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),show Real.sqrt (4:ℝ) = 2 by norm_num] at HH
  have gBound (t : ℝ) (ht : t ∈ Icc a b) :
      |G (t,v)| ≤ M/((-t)*(-v)^2*Real.sqrt (v-t)) := by
    have hp : 0 < Real.sqrt (v-t) := Real.sqrt_pos.2 (sub_pos.2 (ht.2.trans_lt hbv))
    have hden : 0 < 2*S (t,v) := by positivity [hSpos _ (hseg t ht)]
    change |-F (t,v)/(2*S (t,v))| ≤ _
    rw [abs_div,abs_neg,abs_of_pos hden]
    have he : 0 < -t := neg_pos.mpr (ht.2.trans_lt (hbv.trans hv))
    calc
      _ ≤ (M/((-t)*(-v)^2))/(2*S (t,v)) :=
        div_le_div_of_nonneg_right (hSource t ht) hden.le
      _ ≤ (M/((-t)*(-v)^2))/Real.sqrt (v-t) :=
        div_le_div_of_nonneg_left (by positivity) hp (sqComp t ht)
      _ = _ := by ring
  exact rieBC3_thirdScalar_incomingWeight (S := fun t => S (t,v))
    (Z := fun t => partialV D (partialV D (partialV D phi)) (t,v))
    (G := fun t => G (t,v)) hab hbv hv hM hC
    (hG.comp (by fun_prop) hseg) gBound (sqComp a ⟨le_rfl,hab⟩)
    (hSpos _ hb).le sqEnd hEnd (by
      simpa only [G,F,S] using
        rieBC3_thirdScalar_radiusWeightedIntegral hs hclosure hrpos hab hl hh hrect)

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, incoming weighted transport):
above the prescribed characteristic and below the upper graph, the
rectangle for third scalar transport lies in Region I. The restriction
to positive radius preserves each derivative in the estimate. -/
theorem rieBC3_thirdScalarWeighted_aboveCharacteristic_of_rows
    {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U ∈ Ioc (0:ℝ) (1/2),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (Elem.eps1 uIn)),
      let b := Elem.uEps eps
      let D := NCData.regionIEps uIn b c L eps
      ∀ {O r phi : ℝ × ℝ → ℝ}, IsDoubleNullSolution 3 L D O r phi →
      HasCenterData D (phiCenterLog (NCData.cEps c eps)) O r phi →
      ∀ {u v : ℝ}, u ∈ Icc uIn b → b < v → v < 0 → v < NCData.vCurveEps c L eps u →
      ∀ {M C : ℝ}, 0 ≤ M → 0 ≤ C →
      (∀ t ∈ Icc u b, (v-t)/2 ≤ r (t,v)) →
      r (b,v) ≤ 4*(v-b) →
      |partialV D (partialV D (partialV D phi)) (b,v)| ≤ C/(Real.sqrt (-b)*Real.sqrt (-v)*(-v)^2) →
      (∀ t ∈ Icc u b,
        |partialU D (partialV D (partialV D r)) (t,v)*partialV D phi (t,v)+
          2*partialU D (partialV D r) (t,v)*partialV D (partialV D phi) (t,v)+
          partialV D (partialV D (partialV D r)) (t,v)*partialU D phi (t,v)+
          4*partialV D (partialV D r) (t,v)*partialU D (partialV D phi) (t,v)+
          5*partialV D r (t,v)*partialU D (partialV D (partialV D phi)) (t,v)| ≤ M/((-t)*(-v)^2)) →
      |partialV D (partialV D (partialV D phi)) (u,v)| ≤ (4*C+16*M)/(Real.sqrt (-u)*Real.sqrt (-v)*(-v)^2) := by
  obtain ⟨U,hU,HU⟩ := epsilonRegion_uniform_order hn hL
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn eps he b D O r phi hs hd u v hu hv hv0 hcap M C hM hC hR hRb hEnd hRows
  have hcl : D ⊆ closure (interior D) := (HU c hc uIn huIn eps he).2.2
  let A : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let E := D ∩ A
  have hA : IsOpen A := isOpen_lt continuous_fst continuous_snd
  have hED : E ⊆ D := inter_subset_left
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hA
  have hsol := Model2.isDoubleNullSolution_mono hs hED hE
  have hecl : E ⊆ closure (interior E) := Ria279.closureInterior_inter_open6 hA hcl
  have hr (q : ℝ × ℝ) (hq : q ∈ E) : 0 < r q :=
    lt_of_le_of_ne (hd.1 q hq.1).1 (fun hz => (ne_of_lt hq.2) ((hd.1 q hq.1).2.mp hz.symm))
  let l := (b+v)/2
  let h := (v+NCData.vCurveEps c L eps u)/2
  have hl : l < v := by dsimp [l]; linarith only [hv]
  have hh : v < h := by dsimp [h]; linarith only [hcap]
  have hrect : Icc u b ×ˢ Icc l h ⊆ E := by
    intro p hp
    have hb0 : b < 0 := Elem.uEps_neg he.1
    have hs0 := hp.1.2.trans_lt hb0
    have hu0 := hu.2.trans_lt hb0
    have hmon : |p.1| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu0]; exact neg_le_neg hp.1.1
    have hpow : 0 ≤ 1 + NCData.alphaEps c eps/(NCData.cEps c eps)^2 := by
      unfold NCData.alphaEps
      positivity
    have hk : 0 ≤ NCData.curveCoeffEps c L eps :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hcurve : NCData.vCurveEps c L eps u ≤ NCData.vCurveEps c L eps p.1 := by
      have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hmon hpow) hk
      unfold NCData.vCurveEps
      unfold NCData.curveCoeffEps at H
      linarith only [H]
    have hlt : p.1 < p.2 := hp.1.2.trans_lt ((show b < l by dsimp [l]; linarith only [hv]).trans_le hp.2.1)
    have hle : p.2 ≤ NCData.vCurveEps c L eps u :=
      hp.2.2.trans (by dsimp [h]; linarith only [hcap])
    exact ⟨⟨hu.1.trans hp.1.1,hp.1.2,hlt.le,hle.trans hcurve⟩,hlt⟩
  have hseg (t : ℝ) (ht : t ∈ Icc u b) : (t,v) ∈ E := hrect ⟨ht,⟨hl.le,hh.le⟩⟩
  have v1 (f : ℝ × ℝ → ℝ) : EqOn (partialV E f) (partialV D f) E :=
    fun q hq => (Ria279.partials_inter_open6 hA hq.2 f).2
  have u1 (f : ℝ × ℝ → ℝ) : EqOn (partialU E f) (partialU D f) E :=
    fun q hq => (Ria279.partials_inter_open6 hA hq.2 f).1
  have v2 (f : ℝ × ℝ → ℝ) : EqOn (partialV E (partialV E f)) (partialV D (partialV D f)) E :=
    fun q hq => (partialV_congr (v1 f) hq).trans (v1 (partialV D f) hq)
  have v3 (f : ℝ × ℝ → ℝ) :
      EqOn (partialV E (partialV E (partialV E f))) (partialV D (partialV D (partialV D f))) E :=
    fun q hq => (partialV_congr (v2 f) hq).trans (v1 (partialV D (partialV D f)) hq)
  have uv (f : ℝ × ℝ → ℝ) : EqOn (partialU E (partialV E f)) (partialU D (partialV D f)) E :=
    fun q hq => (partialU_congr (v1 f) hq).trans (u1 (partialV D f) hq)
  have uvv (f : ℝ × ℝ → ℝ) :
      EqOn (partialU E (partialV E (partialV E f))) (partialU D (partialV D (partialV D f))) E :=
    fun q hq => (partialU_congr (v2 f) hq).trans (u1 (partialV D (partialV D f)) hq)
  have h := rieBC3_thirdScalar_weightedRectangle (C := C) hsol hecl hr hu.2 hl hh hrect
    hv hv0 hM hC hR hRb
    (by rwa [v3 phi (hseg b ⟨hu.2,le_rfl⟩)])
    (by
      intro t ht
      have hq := hseg t ht
      simpa only [v1 phi hq,v1 r hq,v2 phi hq,v2 r hq,v3 r hq,uv r hq,uv phi hq,
        uvv r hq,uvv phi hq,u1 phi hq] using hRows t ht)
  rwa [v3 phi (hseg u ⟨le_rfl,hu.2⟩)] at h

end CriticalCollapse.RiEps
