module

public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.Gcc258.Cone
public import CriticalCollapse.Proofs.Gcc258.Geometry
public import CriticalCollapse.Proofs.Gcc258.Pasting

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Filter Topology LocRi191 Loc4 GtCt14 SmallSet2.Unique CentreExt

/-- and L.318: a positive-length centre interval inside
the whole datum, with length at most twice the collar's centre width. -/
structure CentreInterval (u₁ uS δ : ℝ) where
  left : ℝ
  right : ℝ
  lower : u₁ ≤ left
  nondegenerate : left < right
  upper : right ≤ uS
  width : right-left ≤ 2*δ

/-- Graph node GT-CONT-C, step 4: assemble the
actual centre triangles, corner solution and cone strip into a backward
development on the collar. This intermediate lemma isolates pasting; its
solution-piece inputs are constructed from DM in the root construction. -/
theorem gtContC_assemble {k : ℕ} {Λ u₁ uS X₂ η δ uA r₀ : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : MixedData k Λ u₁ uS X₂ η a XL Ω r φ)
    (hδ : 0 < δ) (hδη : 2*δ ≤ η) (huA : uA ∈ Icc (uS-η/2) uS) (hu : uA < uS)
    (Sg : CentreInterval u₁ uS δ → Triple)
    (hSg : ∀ I, Sg I ∈ classUJ Λ a I.left (I.right-I.left))
    (hsSg : ∀ I, IsDoubleNullSolution k Λ (centreTriangle I.left I.right)
      (fun p => Real.exp (toNullField (Sg I).2.1 p)) (toNullField (Sg I).1) (toNullField (Sg I).2.2))
    {Y : ℝ × ℝ → ℝ × ℝ × ℝ} (hr₀ : 0 < r₀)
    (hY : IsDoubleNullSolution k Λ (Icc uA uS ×ˢ Icc (uS+η/2) X₂)
      (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2))
    (hpY : ∀ p ∈ Icc uA uS ×ˢ Icc (uS+η/2) X₂, r₀ ≤ (Y p).1)
    (hL : ∀ v ∈ Icc (uS+η/2) X₂, Y (uS,v) = XL v)
    (hB : ∀ u ∈ Icc uA uS, Y (u,uS+η/2) =
      (r (u,uS+η/2),Real.log (Ω (u,uS+η/2)),φ (u,uS+η/2))) :
    ∃ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
      centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
      (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2),
      d.domain = mixedCollar u₁ uS X₂ δ (uS-uA) := by
  classical
  let E := mixedCollar u₁ uS X₂ δ (uS-uA)
  let Kη := Geom.kM (uS-η) uS (uS+η)
  let Q := Icc uA uS ×ˢ Icc (uS+η/2) X₂
  let ι := CentreInterval u₁ uS δ ⊕ Bool
  let S : ι → Set (ℝ × ℝ) := Sum.elim
    (fun I => centreTriangle I.left I.right) (fun b => if b then Q else Kη)
  let O : ι → ℝ × ℝ → ℝ := Sum.elim
    (fun I p => Real.exp (toNullField (Sg I).2.1 p)) (fun b => if b then fun p => Real.exp (Y p).2.1 else Ω)
  let R : ι → ℝ × ℝ → ℝ := Sum.elim
    (fun I => toNullField (Sg I).1) (fun b => if b then fun p => (Y p).1 else r)
  let F : ι → ℝ × ℝ → ℝ := Sum.elim
    (fun I => toNullField (Sg I).2.2) (fun b => if b then fun p => (Y p).2.2 else φ)
  have hcSg (I : CentreInterval u₁ uS δ) : ∀ t ∈ Icc I.left I.right,
      R (Sum.inl I) (t,t) = 0 ∧ partialV (S (Sum.inl I)) (R (Sum.inl I)) (t,t) = 1/2 ∧
      O (Sum.inl I) (t,t) = 1 ∧ F (Sum.inl I) (t,t) = a t := by
    simpa only [S,R,O,F,Sum.elim_inl,add_sub_cancel] using
      gtContC_centreConditions hΛ (sub_pos.mpr I.nondegenerate) (hSg I)
  have hs (i : ι) : IsDoubleNullSolution k Λ (S i) (O i) (R i) (F i) := by
    cases i with
    | inl I => exact hsSg I
    | inr b =>
      cases b
      · exact h.corner_solution
      · exact hY
  have hpos (i : ι) (p : ℝ × ℝ) (hp : p ∈ S i) (hne : p ∉ centerLine) : 0 < R i p := by
    cases i with
    | inl I =>
      have H := (gtCt14_constraints hΛ (sub_pos.mpr I.nondegenerate) (hSg I)).2.2
      apply H p
      · simpa only [S,Sum.elim_inl,add_sub_cancel] using hp
      · exact lt_of_le_of_ne hp.2.1 hne
    | inr b =>
      cases b
      · exact h.corner_positive p hp hne
      · exact hr₀.trans_le (hpY p hp)
  have hnormal (i : ι) (p : ℝ × ℝ) (hp : p ∈ S i ∩ centerLine) :
      R i p = 0 ∧ partialV (S i) (R i) p = 1/2 ∧ O i p = 1 ∧ F i p = a p.1 := by
    have ep : p = (p.1,p.1) := Prod.ext rfl hp.2.symm
    cases i with
    | inl I =>
      have ht : p.1 ∈ Icc I.left I.right := ⟨hp.1.1,hp.2 ▸ hp.1.2.2⟩
      simpa only [← ep] using hcSg I p.1 ht
    | inr b =>
      cases b
      · have ht : p.1 ∈ Icc (uS-η) uS := ⟨hp.1.1,hp.1.2.1⟩
        simpa only [S,R,O,F,Sum.elim_inr,Bool.false_eq_true,ite_false,← ep] using h.corner_centre p.1 ht
      · have hh : p ∈ Q := hp.1
        have he : p.1 = p.2 := hp.2
        exfalso
        linarith [hh.1.2,hh.2.1,h.eta_pos]
  have hCC := gtContC_coneCorner_agree h huA.1 hu hr₀ hY hpY hL hB
  have hag (i j : ι) : EqOn (O i) (O j) (S i ∩ S j) ∧
      EqOn (R i) (R j) (S i ∩ S j) ∧ EqOn (F i) (F j) (S i ∩ S j) := by
    suffices H : ∀ p ∈ S i ∩ S j, O i p = O j p ∧ R i p = R j p ∧ F i p = F j p from
      ⟨fun p hp => (H p hp).1,fun p hp => (H p hp).2.1,fun p hp => (H p hp).2.2⟩
    intro p hp
    have compare (hS : centreTriangle p.1 p.2 ⊆ S i)
        (hT : centreTriangle p.1 p.2 ⊆ S j) (huv : p.1 ≤ p.2) :=
      gtContC_compareAt hΛ (hs i) (hs j) huv hS hT
        (fun q hq hlt => hpos i q hq hlt.ne) (fun q hq hlt => hpos j q hq hlt.ne)
        (fun t ht => hnormal i (t,t) ⟨hS ⟨ht.1,le_rfl,ht.2⟩,rfl⟩)
        (fun t ht => hnormal j (t,t) ⟨hT ⟨ht.1,le_rfl,ht.2⟩,rfl⟩)
    cases i with
    | inl I =>
      cases j with
      | inl J =>
        exact compare (fun q hq => ⟨hp.1.1.trans hq.1,hq.2.1,hq.2.2.trans hp.1.2.2⟩)
          (fun q hq => ⟨hp.2.1.trans hq.1,hq.2.1,hq.2.2.trans hp.2.2.2⟩) hp.1.2.1
      | inr b =>
        cases b
        · exact compare (fun q hq => ⟨hp.1.1.trans hq.1,hq.2.1,hq.2.2.trans hp.1.2.2⟩)
            (fun q hq => ⟨hp.2.1.trans hq.1,
              hq.2.1.trans (hq.2.2.trans (hp.1.2.2.trans I.upper)),hq.2.1,
              hq.2.2.trans hp.2.2.2.2⟩) hp.1.2.1
        · exfalso
          have hpt : p ∈ centreTriangle I.left I.right := hp.1
          have hpq : p ∈ Q := hp.2
          linarith [hpt.2.2,I.upper,hpq.2.1,h.eta_pos]
    | inr b =>
      cases j with
      | inl J =>
        cases b
        · exact compare
            (fun q hq => ⟨hp.1.1.trans hq.1,
              hq.2.1.trans (hq.2.2.trans (hp.2.2.2.trans J.upper)),hq.2.1,
              hq.2.2.trans hp.1.2.2.2⟩)
            (fun q hq => ⟨hp.2.1.trans hq.1,hq.2.1,hq.2.2.trans hp.2.2.2⟩) hp.2.2.1
        · exfalso
          have hpt : p ∈ centreTriangle J.left J.right := hp.2
          have hpq : p ∈ Q := hp.1
          linarith [hpt.2.2,J.upper,hpq.2.1,h.eta_pos]
      | inr c =>
        cases b <;> cases c
        · exact ⟨rfl,rfl,rfl⟩
        · exact ⟨(hCC.1 ⟨hp.2,hp.1⟩).symm,(hCC.2.1 ⟨hp.2,hp.1⟩).symm,
            (hCC.2.2 ⟨hp.2,hp.1⟩).symm⟩
        · exact ⟨hCC.1 hp,hCC.2.1 hp,hCC.2.2 hp⟩
        · exact ⟨rfl,rfl,rfl⟩
  have hcov : ∀ p ∈ E, ∃ i : ι, p ∈ S i ∧ S i ∈ 𝓝[E] p := by
    intro p hp
    rcases gtContC_pieceCover (uA := uA) (a := uS-uA) h.eta_pos hδ hδη (sub_pos.mpr hu)
      (by linarith [huA.1]) (by ring) p hp with hc | hq | ⟨α,β,hα,hαβ,hβ,hw,hpT,hnT⟩
    · exact ⟨Sum.inr false,hc⟩
    · exact ⟨Sum.inr true,hq⟩
    · exact ⟨Sum.inl ⟨α,β,hα,hαβ,hβ,hw⟩,hpT,hnT⟩
  have hX : uS < X₂ := by linarith [h.eta_pos,h.eta_right]
  obtain ⟨hrel,hpast,hdata⟩ := gtContC_collarGeometry (u₁ := u₁) (uS := uS)
    (X₂ := X₂) (δ := δ) (a := uS-uA) h.u_lt.le hX.le hδ (sub_pos.mpr hu)
  have hE : UniqueDiffOn ℝ E := by
    exact (gtContU_uniqueDiff_kM h.u_lt hX).inter
      ((isOpen_lt (continuous_snd.sub continuous_fst) continuous_const).union
        (isOpen_lt continuous_const continuous_fst))
  obtain ⟨Ω₀,r₁,φ₀,hsol,he,hdV⟩ := gtContC_paste h.order hE S O R F hs hcov hag
  have hc : ∀ p ∈ E ∩ centerLine, r₁ p = 0 ∧ partialV E r₁ p = 1/2 ∧
      Ω₀ p = 1 ∧ φ₀ p = a p.1 := by
    intro p hp
    obtain ⟨i,hpi,hni⟩ := hcov p hp.1
    have hn := hnormal i p ⟨hpi,hp.2⟩
    exact ⟨((he i).2.1 ⟨hp.1,hpi⟩).trans hn.1,
      (hdV i p ⟨hp.1,hpi⟩ hni).trans hn.2.1,
      ((he i).1 ⟨hp.1,hpi⟩).trans hn.2.2.1,
      ((he i).2.2 ⟨hp.1,hpi⟩).trans hn.2.2.2⟩
  have hvertex : XL uS = (0,0,a uS) := by
    have H := h.corner_cone uS ⟨le_rfl,by linarith [h.eta_pos]⟩
    have C := h.corner_centre uS ⟨by linarith [h.eta_pos],le_rfl⟩
    rw [C.1,C.2.2.1,C.2.2.2,Real.log_one] at H
    exact H.symm
  have hcone (v : ℝ) (hv : v ∈ Icc uS X₂) :
      Ω₀ (uS,v) = Real.exp (XL v).2.1 ∧ r₁ (uS,v) = (XL v).1 ∧ φ₀ (uS,v) = (XL v).2.2 := by
    have hpData : (uS,v) ∈ Geom.dataM u₁ uS X₂ := Or.inr ⟨rfl,hv⟩
    have hpE := hdata hpData
    by_cases hvη : v ≤ uS+η
    · have hpK : (uS,v) ∈ Kη := ⟨by linarith [h.eta_pos],le_rfl,hv.1,hvη⟩
      have eq := h.corner_cone v ⟨hv.1,hvη⟩
      have eo := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) eq
      have hr := congrArg Prod.fst eq
      have hf := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) eq
      have eΩ : Ω (uS,v) = Real.exp (XL v).2.1 := by
        rw [← eo,Real.exp_log (h.corner_solution.2.2.2.2.2.1 _ hpK)]
      exact ⟨((he (Sum.inr false)).1 ⟨hpE,hpK⟩).trans eΩ,
        ((he (Sum.inr false)).2.1 ⟨hpE,hpK⟩).trans hr,
        ((he (Sum.inr false)).2.2 ⟨hpE,hpK⟩).trans hf⟩
    · have hvQ : v ∈ Icc (uS+η/2) X₂ := ⟨by linarith [h.eta_pos],hv.2⟩
      have hpQ : (uS,v) ∈ Q := ⟨⟨hu.le,le_rfl⟩,hvQ⟩
      have eq := hL v hvQ
      exact ⟨((he (Sum.inr true)).1 ⟨hpE,hpQ⟩).trans (congrArg (fun z : ℝ × ℝ × ℝ => Real.exp z.2.1) eq),
        ((he (Sum.inr true)).2.1 ⟨hpE,hpQ⟩).trans (congrArg Prod.fst eq),
        ((he (Sum.inr true)).2.2 ⟨hpE,hpQ⟩).trans (congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) eq)⟩
  have hd : ∀ p ∈ Geom.dataM u₁ uS X₂,
      Ω₀ p = Real.exp (mixedDatum uS a XL p).2.1 ∧
        r₁ p = (mixedDatum uS a XL p).1 ∧ φ₀ p = (mixedDatum uS a XL p).2.2 := by
    intro p hp
    by_cases huS : p.1 = uS
    · have hv : p.2 ∈ Icc uS X₂ := by
        have hpk := (hdata hp).1
        exact ⟨huS ▸ hpk.2.2.1,hpk.2.2.2⟩
      have ep : p = (uS,p.2) := Prod.ext huS rfl
      simpa only [mixedDatum,huS,ite_true,← ep] using hcone p.2 hv
    · have hg : p ∈ centerLine := by
        rcases hp with hp | hp
        · exact hp.1
        · exact False.elim (huS hp.1)
      have H := hc p ⟨hdata hp,hg⟩
      simpa only [mixedDatum,huS,ite_false,Real.exp_zero] using ⟨H.2.2.1,H.1,H.2.2.2⟩
  refine ⟨⟨E,Ω₀,r₁,φ₀,fun _ hp => hp.1,hrel,hpast,hdata,hsol,
    ⟨fun p hp => (hd p hp).1,fun p hp => (hd p hp).2.1,fun p hp => (hd p hp).2.2⟩,?_,hc⟩,rfl⟩
  intro p hp hne
  obtain ⟨i,hpi,_⟩ := hcov p hp
  rw [(he i).2.1 ⟨hp,hpi⟩]
  exact hpos i p hpi hne

end CriticalCollapse.Gcc258
