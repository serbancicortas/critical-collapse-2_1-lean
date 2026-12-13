module

public import CriticalCollapse.Proofs.BnChainC.CanonicalFieldEstimate
public import CriticalCollapse.Proofs.GC3.Cls

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull Geom GGGou2 NCData
open GtCore148 GtCt14 Loc4b

private theorem outgoingLogJetsBound (B : ℝ) (hB : 0 < B) :
    ∃ K ≥ 0, ∀ {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ S → ContDiffOn ℝ 3 f S →
      (∀ q ∈ S, B⁻¹ ≤ f q) →
      (∀ w : List Bool, w.length ≤ 3 → ∀ q ∈ S, |wordPartial S w f q| ≤ B) →
      ∀ q ∈ S,
        |partialU S (partialU S (fun x => Real.log (f x))) q| ≤ K ∧
        |partialU S (partialU S (partialU S (fun x => Real.log (f x)))) q| ≤ K := by
  obtain ⟨L,hL,hInv⟩ := gt22_inverseJets_uniform 2 B⁻¹ B (inv_pos.mpr hB) hB.le
  refine ⟨2^2*B*L,by positivity,?_⟩
  intro S f hS hf hLower hWords
  have hne : ∀ q ∈ S, f q ≠ 0 := fun q hq => ((inv_pos.mpr hB).trans_le (hLower q hq)).ne'
  have hf2 : ContDiffOn ℝ 2 f S := hf.of_le (by norm_num)
  have hJet := gt22_jetDist_of_words 3 hWords
  have hProduct := jetBound_mul hS hB.le hL (pd_contDiffOn hS hf true) (hf2.inv hne)
    (hJet.pd_zero true) (hInv S hS f hf2 hJet.lower hLower)
  have hEq : EqOn (fun q => pd S true f q * (f q)⁻¹)
      (pd S true (fun q => Real.log (f q))) S :=
    (GC3.pd_log hS (hf.differentiableOn (by norm_num)) hne true).symm
  have hLog := hProduct.congr hEq (fun _ _ => rfl)
  intro q hq
  exact ⟨gt22_words_of_jetDist [true] hLog (by decide) q hq,
    gt22_words_of_jetDist [true,true] hLog (by decide) q hq⟩

/-- Graph nodes BNC-08#steps-1-3 and BNC-08#step-4
. The matched early and late transports on the
literal retained polygon give the two pure outgoing radius rows, the
second scalar and log-lapse rows, and the third scalar and log-lapse rows.
The scalar bound of order two holds also on the near-centre patch.
The complete BN-05 and qualified BNCD-Z conclusions are the open inputs. -/
theorem bnc08_steps14_at_actual_cutoff_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u,b0VGamma n u)=0 ∧
        φbg (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (hOrder : ∀ ε ∈ Icc εa εb, |uIn| <
      (NCData.curveCoeffEps (b0c n) Λ ε) ^
        (-(1 / ((NCData.cEps (b0c n) ε) ^ 2 + 1))))
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate n (uEps εa/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma n (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),

    ∀ {H5 H6 : Prop}
      (_hBncdZ :
        (∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc εa εb,
          let S := bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
          ∀ p ∈ S, M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
        (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
            |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)),
    H5 → H6 →
    ∃ K > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
      let U := partialU (D ε)
      let ω := fun q => Real.log (Ω ε q)
      (|U (U (r ε)) p| ≤ K ∧ |U (U (U (r ε))) p| ≤ K ∧
        |U (U (φ ε)) p| ≤ K ∧ |U (U ω) p| ≤ K) ∧
      (|U (U (U (φ ε))) p| ≤ K ∧ |U (U (U ω)) p| ≤ K) := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 H5 H6 hBncdZ h5 h6
  obtain ⟨B,hB,hFields⟩ := bn05f_field_estimate_at_actual_cutoff_of_inputs
    hn hΛ huIn hu1 hV0 hab hJ hbg hExterior hOrder hW hWidth
    (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05 hBncdZ h5 h6
  obtain ⟨L,_,hLog⟩ := outgoingLogJetsBound B hB
  have hTerms (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ D ε)
      (i j : ℕ) (hij : i+j ≤ 3) :
      |((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| ≤ B ∧
      |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| ≤ B ∧
      |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p| ≤ B := by
    have hi : i ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
    have hj : j ∈ Finset.range (4-i) := Finset.mem_range.mpr (by omega)
    have hinner := Finset.single_le_sum (f := fun j =>
      |((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
      |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
      |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p|)
      (fun k _ => by positivity) hj
    have houter := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (4-i),
      (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
       |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
       |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p|))
      (fun k _ => Finset.sum_nonneg (fun _ _ => by positivity)) hi
    have htotal := hinner.trans (houter.trans (hFields ε hε p hp).1)
    exact ⟨by linarith only [htotal, abs_nonneg (((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p),
        abs_nonneg (((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p)],
      by linarith only [htotal, abs_nonneg (((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p),
        abs_nonneg (((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p)],
      by linarith only [htotal, abs_nonneg (((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p),
        abs_nonneg (((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p)]⟩
  obtain ⟨δ,hδ,hWidths,_,_⟩ := bncdThm_early_and_near_rows_at_actual_cutoff_of_inputs
    hn hΛ huIn hu1 hV0 hab hJ hbg hExterior hOrder hW hWidth
    (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05 hBncdZ
  obtain ⟨_,_,hBack⟩ := hBn05
  let K := max B L
  have hBK : B ≤ K := le_max_left _ _
  have hLK : L ≤ K := le_max_right _ _
  refine ⟨K,hB.trans_le hBK,?_⟩
  intro ε hε p hp
  have he := hJ hε
  have hStar : ε ∈ Ioo 0 εStar :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hS := (hBack ε hStar).1
  have hRight : uEps ε < X ε := by linarith [(hWidths ε hε).2]
  have hClosure := (bncdU1_polygon_geometry (hWidths ε hε).1 hRight).1
  have hWords := bn05f_words_of_canonical hS.2.1 hClosure hS.2.2.1
    (fun i j hij q hq => (hTerms ε hε q hq i j hij).1)
  obtain ⟨hLog2,hLog3⟩ := hLog hS.2.1 hS.2.2.1
    (fun q hq => (hFields ε hε q hq).2.1) hWords p hp
  have h2 := hTerms ε hε p hp 2 0 (by decide)
  have h3 := hTerms ε hε p hp 3 0 (by decide)
  have iter2 (f : ℝ × ℝ → ℝ) :
      ((partialU (D ε))^[2] f) = partialU (D ε) (partialU (D ε) f) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
  have iter3 (f : ℝ × ℝ → ℝ) :
      ((partialU (D ε))^[3] f) = partialU (D ε) (partialU (D ε) (partialU (D ε) f)) := by
    rw [Function.iterate_succ_apply', iter2]
  simp only [Function.iterate_zero, id_eq, iter2] at h2
  simp only [Function.iterate_zero, id_eq, iter3] at h3
  exact ⟨⟨h2.2.1.trans hBK,h3.2.1.trans hBK,h2.2.2.trans hBK,hLog2.trans hLK⟩,
    h3.2.2.trans hBK,hLog3.trans hLK⟩

end CriticalCollapse.BnChainC
