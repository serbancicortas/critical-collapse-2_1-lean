module

public import CriticalCollapse.Proofs.RrChainB.ChartSubinterval
public import CriticalCollapse.Proofs.DoubleNull.Reparam

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set DoubleNull

/-- RR-64-B §3.5. The integral correction acts on closed-domain scalar
jets with one outgoing Jacobian and leaves the incoming jets invariant.
Only the first two derivatives of the chart are used, so the formulas
also hold on the strip crossing the vertex of the anomaly extension. -/
theorem rr64b1_correctedPartials {a b : ℝ} {H : ℝ → ℝ}
    {P : Set (ℝ × ℝ)} (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hP : UniqueDiffOn ℝ P) (hJ : MapsTo Prod.snd P (Icc a b)) :
    let J := Icc a b
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let F := fun q : ℝ × ℝ => (q.1,g q.2)
    let E := F '' P
    let w := fun q : ℝ × ℝ => (q.1,gi q.2)
    UniqueDiffOn ℝ E ∧
      (∀ q ∈ E, w q ∈ P ∧ F (w q) = q) ∧
      (∀ q ∈ P, w (F q) = q) ∧
      ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 f P →
        (∀ q ∈ P,
          partialU E (f ∘ w) (F q) = partialU P f q ∧
          partialV E (f ∘ w) (F q) = Real.exp (-H q.2)*partialV P f q) ∧
        (ContDiffOn ℝ 2 f P → ∀ q ∈ P,
          partialU E (partialU E (f ∘ w)) (F q) = partialU P (partialU P f) q ∧
          partialU E (partialV E (f ∘ w)) (F q) =
            Real.exp (-H q.2)*partialU P (partialV P f) q) := by
  intro J g gi F E w
  have hg (v : ℝ) (hv : v ∈ J) :
      HasDerivWithinAt g (Real.exp (H v)) J v :=
    RrChainB.rrF1ChDef_hasDerivWithinAt hH.continuousOn hv
  let K := Icc (g a) (g b)
  have hd : IsIncrDiffeoOn 2 g gi J K :=
    RrChainB.rrF1ChDef_subintervalDiffeomorphism hab 1 hH hg
  let R : IsNullReparam 2 id id g gi univ univ J K P E := {
    hf := {
      ordConnected := ordConnected_univ
      ordConnected' := ordConnected_univ
      nontrivial := nontrivial_univ
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := strictMono_id.strictMonoOn _ }
    hg := hd
    sub := fun q hq => ⟨mem_univ _,hJ hq⟩
    image := rfl }
  have hE := R.uniqueDiffOn_image (by norm_num) hP
  have hback (q : ℝ × ℝ) (hq : q ∈ E) : w q ∈ P ∧ F (w q) = q :=
    ⟨(R.mem hq).1,(R.mem hq).2.1⟩
  have hw (q : ℝ × ℝ) (hq : q ∈ P) : w (F q) = q := (R.mem_image hq).2
  have hforward (q : ℝ × ℝ) (hq : q ∈ P) : F q ∈ E := (R.mem_image hq).1
  have hJac (q : ℝ × ℝ) (hq : q ∈ P) :
      derivWithin gi K (F q).2 = Real.exp (-H q.2) := by
    rw [hd.derivWithin_inv_eq (by norm_num) (hd.mapsTo (hJ hq))]
    rw [hd.leftInvOn (hJ hq), (hg _ (hJ hq)).derivWithin (hd.uniqueDiffOn _ (hJ hq)),
      Real.exp_neg]
  have hfirst (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f P) (q : ℝ × ℝ) (hq : q ∈ P) :
      partialU E (f ∘ w) (F q) = partialU P f q ∧
      partialV E (f ∘ w) (F q) = Real.exp (-H q.2)*partialV P f q := by
    have h := (partials_of_reparam R (by norm_num : 1 ≤ (1:ℕ)) hE (hforward q hq)).1
      (h := f) (show DifferentiableWithinAt ℝ f P (w (F q)) by
        rw [hw q hq]
        exact hf.differentiableOn (by norm_num) q hq)
    change DifferentiableWithinAt ℝ (f ∘ w) E (F q) ∧
      partialU E (f ∘ w) (F q) =
        derivWithin id univ (F q).1 * partialU P f (w (F q)) ∧
      partialV E (f ∘ w) (F q) =
        derivWithin gi K (F q).2 * partialV P f (w (F q)) at h
    simpa only [hw q hq,derivWithin_univ,deriv_id,one_mul,hJac q hq] using h.2
  refine ⟨hE,hback,hw,?_⟩
  intro f hf
  refine ⟨hfirst f hf,?_⟩
  intro hf₂ q hq
  have hU := contDiffOn_partialU (n := 1) hf₂ hP
  have hV := contDiffOn_partialV (n := 1) hf₂ hP
  constructor
  · apply Eq.trans (partialU_congr (g := partialU P f ∘ w) ?_ (hforward q hq))
      (hfirst _ hU q hq).1
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact (hfirst f hf p hp).1.trans (congrArg (partialU P f) (hw p hp)).symm
  · let c := fun v => Real.exp (-H (gi v))
    have hc : ContDiffOn ℝ 1 c K :=
      ((hH.comp (hd.contDiffOn_inv.of_le (by norm_num)) hd.mapsTo_inv).neg).exp
    have hEq : EqOn (partialV E (f ∘ w))
        (fun x => c x.2 * partialV P f (w x)) E := by
      rintro x ⟨p,hp,rfl⟩
      change partialV E (f ∘ w) (F p) =
        Real.exp (-H (gi (g p.2))) * partialV P f (w (F p))
      rw [hw p hp,hd.leftInvOn (hJ hp)]
      exact (hfirst f hf p hp).2
    rw [partialU_congr hEq (hforward q hq)]
    have hpK := hd.mapsTo (hJ hq)
    have h := (partials_of_reparam R (by norm_num : 1 ≤ (1:ℕ)) hE (hforward q hq)).2.1
      (c := c) (h := partialV P f)
      (hc.differentiableOn (by norm_num) _ hpK)
      (show DifferentiableWithinAt ℝ (partialV P f) P (w (F q)) by
        rw [hw q hq]
        exact hV.differentiableOn (by norm_num) q hq)
    change partialU E (fun x => c x.2 * partialV P f (w x)) (F q) =
      c (g q.2) * (derivWithin id univ q.1 * partialU P (partialV P f) (w (F q))) at h
    simpa only [c,hd.leftInvOn (hJ hq),hw q hq,derivWithin_univ,deriv_id,one_mul] using h


/-- RR-64-B §3.5 (B1-Ωu and B1-ΩV). On the actual closed corrected
image the incoming logarithmic lapse jet is invariant and the outgoing
one is the signed anomaly subtraction times the inverse Jacobian. -/
theorem rr64b1_correctedLapsePartials {a b : ℝ} {H : ℝ → ℝ}
    {P : Set (ℝ × ℝ)} {O : ℝ × ℝ → ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hP : UniqueDiffOn ℝ P) (hJ : MapsTo Prod.snd P (Icc a b))
    (hO : ContDiffOn ℝ 1 O P) (hPos : ∀ q ∈ P, 0 < O q) :
    let J := Icc a b
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let F := fun q : ℝ × ℝ => (q.1,g q.2)
    let E := F '' P
    let w := fun q : ℝ × ℝ => (q.1,gi q.2)
    let O' := fun q => O (w q) * Real.exp (-H (gi q.2))
    ∀ q ∈ P,
      O' (F q) = O q * Real.exp (-H q.2) ∧
      partialU E (fun z => Real.log (O' z)) (F q) =
        partialU P (fun z => Real.log (O z)) q ∧
      partialV E (fun z => Real.log (O' z)) (F q) =
        Real.exp (-H q.2) *
          (partialV P (fun z => Real.log (O z)) q - derivWithin H J q.2) := by
  intro J g gi F E w O' q hq
  obtain ⟨hE,hback,hw,HP⟩ := rr64b1_correctedPartials hab hH hP hJ
  have hwq : w (F q) = q := hw q hq
  have hmem : F q ∈ E := ⟨q,hq,rfl⟩
  let f := fun z => Real.log (O z)-H z.2
  have hf₁ := hO.log (fun z hz => (hPos z hz).ne')
  have hf₂ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => H z.2) P :=
    hH.comp contDiffOn_snd hJ
  have hf : ContDiffOn ℝ 1 f P := hf₁.sub hf₂
  have heq : EqOn (fun z => Real.log (O' z)) (f ∘ w) E := by
    intro z hz
    change Real.log (O (w z) * Real.exp (-H (gi z.2))) =
      Real.log (O (w z)) - H (gi z.2)
    rw [Real.log_mul (hPos _ (hback z hz).1).ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  have hjet := (HP f hf).1 q hq
  have hh := partialV_comp_snd (hP q hq) hJ
    ((hH.differentiableOn (by norm_num) _ (hJ hq)).hasDerivWithinAt)
  have hlogD := hf₁.differentiableOn (by norm_num) q hq
  have hHD := hf₂.differentiableOn (by norm_num) q hq
  refine ⟨?_,?_,?_⟩
  · change O (w (F q))*Real.exp (-H (w (F q)).2) = _
    rw [hwq]
  · rw [partialU_congr heq hmem,hjet.1]
    exact (partialU_sub (hP q hq) hlogD hHD).trans (by rw [hh.1,sub_zero])
  · rw [partialV_congr heq hmem,hjet.2]
    congr 1
    exact (partialV_sub (hP q hq) hlogD hHD).trans (by rw [hh.2])

end CriticalCollapse.RrChainD
