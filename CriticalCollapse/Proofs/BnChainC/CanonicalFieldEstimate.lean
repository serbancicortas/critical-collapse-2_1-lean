module

public import CriticalCollapse.Proofs.BnChainC.CanonicalOverlap
public import CriticalCollapse.Proofs.BnChainC.CanonicalLateTransport
public import CriticalCollapse.Proofs.BnChainC.SourceBoundCompletion

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull Geom GGGou2 NCData CentreExt

/-- Graph node BN-05f. The field estimate on the actual retained
polygon follows from full BN-05 and qualified BNCD-Z. The width used to
start the pure outgoing transports is contained in the identified
near-centre region and overlaps the early ingoing transport. The late
region uses the outgoing trace estimates through both closed endpoints.
The C4 chart and inverse norm clause of BN-05f is separate. -/
theorem bn05f_field_estimate_at_actual_cutoff_of_inputs {n : ℕ} (hn : 4 ≤ n)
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
    ∃ B > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p|)) ≤ B ∧
      B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (D ε) (r ε) p := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 H5 H6 hBncdZ h5 h6
  obtain ⟨δ,hδ,hWidths,⟨A,hA,hNear⟩,E,hE,hEarly⟩ :=
    bncdThm_early_and_near_rows_at_actual_cutoff_of_inputs hn hΛ huIn hu1 hV0 hab hJ
      hbg hExterior hOrder hW hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05 hBncdZ
  have hRad := bncdThm_radius_at_actual_cutoff_of_bn05 hn hΛ huIn hu1 hV0 hab hJ hbg
    hExterior hW.le hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05
  obtain ⟨B,hB,hFirst⟩ :=
    (bncdThm_first_rows_at_actual_cutoff_of_inputs hn hΛ huIn hu1 hV0 hab hJ
      hbg hExterior hOrder hW hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ)
      hBn05 hBncdZ).2 h5 h6
  obtain ⟨hea,_⟩ := bnc0901S_compact_upper hab hJ
  have hc (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 :=
    ⟨(hWidths ε hε).1.le,uEps_neg (hea.trans_le hε.1)⟩
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p :=
    fun p hp => (hExterior p hp).2.trans_le (hExterior p hp).1
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW.le hc hbg.1 hExt hWidth
  obtain ⟨T,hT,hLate⟩ := bncdThm_late_rows_from_source_of_inputs hn hΛ huIn hu1 hV0 hab hJ
    hbg hExterior hOrder (κ₁ := κ₁) (Vcut := Vcut) (Ω := Ω) (r := r) (φ := φ)
    hBn05 hCut hRad hBncdZ h5 h6
  let C := max B (max E T)
  have hBC : B ≤ C := le_max_left _ _
  have hEC : E ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hTC : T ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let J := Icc εa εb
  let ω := fun ε q => Real.log (Ω ε q)
  let s := fun ε => chart (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
  have hAway (ε : ℝ) (hε : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε)
      (hg : δ/2 ≤ p.2-p.1) :
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |((partialV (D ε))^[j] (φ ε)) p| ≤ C ∧
        |((partialV (D ε))^[j] (ω ε)) p| ≤ C) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU (D ε) ((partialV (D ε))^[j] (φ ε)) p| ≤ C ∧
        |partialU (D ε) ((partialV (D ε))^[j] (ω ε)) p| ≤ C) := by
    by_cases hpEarly : p.2 ≤ s ε
    · obtain ⟨hv,hu⟩ := hEarly ε hε p ⟨hp.1,hp.2.1,hp.2.2.1,hpEarly⟩ hg
      refine ⟨?_,fun j hj => ⟨(hu j hj).2.1.trans hEC,(hu j hj).2.2.1.trans hEC⟩⟩
      intro j hj hj'
      have h := (hv j hj hj').1
      constructor <;> linarith [hEC,abs_nonneg (((partialV (D ε))^[j] (r ε)) p),
        abs_nonneg (((partialV (D ε))^[j] (φ ε)) p),
        abs_nonneg (((partialV (D ε))^[j] (ω ε)) p)]
    · have hs : s ε = chart (coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε))) := by
        simp [s,vCurve,vCurveEps,cEps,zEps,alphaEps,zC,alphaC,neg_mul]
      have hsp : chart (coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε))) ≤ p.2 :=
        hs ▸ (lt_of_not_ge hpEarly).le
      obtain ⟨hv,hu⟩ := hLate ε hε p hp hsp
      refine ⟨?_,fun j hj => ⟨(hu j hj).2.1.trans hTC,(hu j hj).2.2.1.trans hTC⟩⟩
      intro j hj hj'
      have h := (hv j hj hj').1
      constructor <;> linarith [hTC,abs_nonneg (((partialV (D ε))^[j] (r ε)) p),
        abs_nonneg (((partialV (D ε))^[j] (φ ε)) p),
        abs_nonneg (((partialV (D ε))^[j] (ω ε)) p)]
  have hStar : J ⊆ Ioo 0 εStar := fun ε hε =>
    ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨_,_,hBack⟩ := hBn05
  have hSol (ε : ℝ) (hε : ε ∈ J) := (hBack ε (hStar hε)).1
  have hRight (ε : ℝ) (hε : ε ∈ J) : uEps ε < X ε := by
    linarith [(hWidths ε hε).2]
  have hTriangle (ε : ℝ) (hε : ε ∈ J) : centreTriangle uIn (uEps ε) ⊆ D ε :=
    fun _ hp => ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (hRight ε hε).le⟩
  have hNorm (ε : ℝ) (hε : ε ∈ J) :
      Model2.IsCenterNormalized (centreTriangle uIn (uEps ε)) (r ε) := by
    have hcen := (hBack ε (hStar hε)).2.2.2.1
    constructor
    · ext p
      constructor
      · rintro ⟨hp,hzero⟩
        refine ⟨hp,?_⟩
        by_contra hncen
        have hrpos := (hBack ε (hStar hε)).2.2.2.2.2.1 p (hTriangle ε hε hp) hncen
        linarith
      · rintro ⟨hp,hdiag⟩
        exact ⟨hp,(hcen p ⟨hTriangle ε hε hp,hdiag⟩).1⟩
    · intro t ht
      rw [Model2.partialV_subset (hTriangle ε hε)
        (uniqueDiffOn_centreTriangle (hWidths ε hε).1) ht
        ((hSol ε hε).2.2.2.1.differentiableOn (by norm_num) _ (hTriangle ε hε ht))]
      exact (hcen (t,t) ⟨hTriangle ε hε ht,rfl⟩).2.2.1
  have hCentre (ε : ℝ) (hε : ε ∈ J) (t : ℝ) (ht : t ∈ Icc uIn (uEps ε)) :
      Ω ε (t,t)=1 :=
    ((hBack ε (hStar hε)).2.2.2.1 (t,t)
      ⟨⟨ht.1,ht.2,le_rfl,ht.2.trans (hRight ε hε).le⟩,rfl⟩).2.1
  have hC : 0 ≤ C := hB.le.trans hBC
  have hFirst' (ε : ℝ) (hε : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε)
      (f : ℝ × ℝ → ℝ) (hf : f ∈ [r ε,φ ε,ω ε]) :
      |f p| ≤ C ∧ |partialU (D ε) f p| ≤ C ∧ |partialV (D ε) f p| ≤ C := by
    obtain ⟨hLo,hHi,hr0,hr,hφ,hf'⟩ := hFirst ε hε p hp
    have hmem : f ∈ [r ε,φ ε,ω ε,Ω ε] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢
      tauto
    have hd := hf' f hmem
    refine ⟨?_,(le_of_add_le_of_nonneg_left hd (abs_nonneg _)).trans hBC,
      (le_of_add_le_of_nonneg_right hd (abs_nonneg _)).trans hBC⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by simpa [abs_of_nonneg hr0] using hr : _ ≤ B).trans hBC
    · exact hφ.trans hBC
    · have hB' : 0 < B := hB
      have hpos : 0 < Ω ε p := (hSol ε hε).2.2.2.2.2.1 p hp
      have hupper : Real.log (Ω ε p) ≤ B :=
        (Real.log_le_log hpos hHi).trans (by linarith [Real.log_le_sub_one_of_pos hB])
      have hlower : -B ≤ Real.log (Ω ε p) := by
        have h := Real.log_le_log (inv_pos.mpr hB) hLo
        rw [Real.log_inv] at h
        linarith [Real.log_le_sub_one_of_pos hB]
      exact (abs_le.mpr ⟨hlower,hupper⟩).trans hBC
  have hOmegaBound (ε : ℝ) (hε : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |Ω ε p| ≤ C := by
    rw [abs_of_pos ((hSol ε hε).2.2.2.2.2.1 p hp)]
    exact (hFirst ε hε p hp).2.1.trans hBC
  obtain ⟨M,hM,hXi⟩ := bn05f_xi_rows_from_source hδ hC hA
    (fun ε hε => (hWidths ε hε).1) (fun ε hε => (hWidths ε hε).2)
    hSol hOmegaBound hFirst' (by
      intro ε hε p hp hgap f hf i hi j hij
      obtain ⟨hv,hu⟩ := hAway ε hε p hp hgap
      have hscalar : f = φ ε ∨ f = ω ε := by simpa using hf
      interval_cases i
      · cases j with
        | zero =>
          simpa only [Function.iterate_zero,id_eq] using
            (hFirst' ε hε p hp f (by simp only [List.mem_cons,List.not_mem_nil,or_false]; tauto)).1
        | succ j =>
          obtain ⟨hf₁,hf₂⟩ := hv (j+1) (by omega) (by omega)
          rcases hscalar with rfl | rfl <;> assumption
      · obtain ⟨hf₁,hf₂⟩ := hu j (by omega)
        rcases hscalar with rfl | rfl
        · simpa only [Function.iterate_one] using hf₁
        · simpa only [Function.iterate_one] using hf₂)
    (fun ε hε p hp hgap => (hNear ε hε p hp hgap).2)
  obtain ⟨m,hm,hLower⟩ := hRad
  have hSpan (ε : ℝ) (hε : ε ∈ J) : X ε-uIn ≤ chart V0-uIn := by
    have hneg : uEps εa/4 < 0 := by linarith [uEps_neg hea]
    exact sub_le_sub_right
      ((bnc01_common_smooth (show 1 ≤ n by omega) hneg).2.1.monotone (hCut hε).2) _
  let L := max 0 (chart V0-uIn)
  obtain ⟨N,hN,hJets⟩ := bn05f_all_jets_on_polygon (L := L) hδ hm hM.le hA (le_max_left _ _)
    (fun ε hε => (hWidths ε hε).1) hRight
    (fun ε hε => (hSpan ε hε).trans (le_max_right _ _))
    hSol hNorm hCentre (fun ε hε p hp => (hLower ε hε p hp).2.1) hXi hNear
  let K := max (16*(3*N)) (max B m⁻¹)
  have hBK : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hMK : m⁻¹ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK := hB.trans_le hBK
  refine ⟨K,hK,?_⟩
  intro ε hε p hp
  refine ⟨?_,((inv_le_inv₀ hK hB).mpr hBK).trans (hFirst ε hε p hp).1,
    ?_⟩
  · have hcl := (BnChainB.bncdU1_polygon_geometry (hWidths ε hε).1 (hRight ε hε)).1
    have hs := hSol ε hε
    have term (i j : ℕ) (hij : i+j ≤ 3) :
        |((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
        |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
        |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p| ≤ 3*N := by
      have hO := bn05f_canonical_of_words hs.2.1 hcl hs.2.2.1
        (fun w hw q hq => (hJets ε hε w hw q hq).1) i j hij hp
      have hR := bn05f_canonical_of_words hs.2.1 hcl
        (hs.2.2.2.1.of_le (by norm_num))
        (fun w hw q hq => (hJets ε hε w hw q hq).2.1) i j hij hp
      have hP := bn05f_canonical_of_words hs.2.1 hcl hs.2.2.2.2.1
        (fun w hw q hq => (hJets ε hε w hw q hq).2.2) i j hij hp
      linarith
    calc
      _ ≤ ∑ i ∈ Finset.range 4, ∑ _j ∈ Finset.range (4-i), (3*N) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact term i j (by simp only [Finset.mem_range] at hi hj; omega)
      _ ≤ ∑ _i ∈ Finset.range 4, 4*(3*N) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le 4 i) (by positivity)
      _ ≤ K := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
        convert le_max_left (16*(3*N)) (max B m⁻¹) using 1 <;> ring
  · have h := (inv_le_inv₀ hK (inv_pos.mpr hm)).mpr hMK
    rw [inv_inv] at h
    exact h.trans (hLower ε hε p hp).1

end CriticalCollapse.BnChainC
