module

public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.RrChainD.MixedChartTransfer

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set Geom LocRi191

/-- GT-CONT §2.9 and BNASM-CLOSE L.49–58. Truncation at a closed
outgoing edge preserves the backward development with the same fields,
including the within-domain central derivative. -/
def bnasm_truncateMixedDevelopment {k : ℕ} {Λ uIn t X b : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hb : t < b) (hbX : b ≤ X)
    (d : BackwardDevelopment k Λ (kM uIn t X) (dataM uIn t X) centerLine a Ωd rd φd) :
    BackwardDevelopment k Λ (kM uIn t b) (dataM uIn t b) centerLine a Ωd rd φd := by
  let K := kM uIn t b
  let D := d.domain ∩ K
  have hK : K ⊆ kM uIn t X := fun _ hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hbX⟩
  have hData := (show dataM uIn t b ⊆ dataM uIn t X by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.trans hbX⟩)
  have hDataK : dataM uIn t b ⊆ K := by
    rintro p (hp | hp)
    · exact ⟨hp.2.1,hp.2.2,hp.1.le,hp.1.ge.trans (hp.2.2.trans hb.le)⟩
    · exact ⟨hu.le.trans hp.1.ge,hp.1.le,hp.1.le.trans hp.2.1,hp.2.2⟩
  have hOpen : ∃ O, IsOpen O ∧ D = O ∩ K := by
    obtain ⟨O,hO,heq⟩ := d.relativeOpen
    refine ⟨O,hO,?_⟩
    change d.domain ∩ K = O ∩ K
    rw [heq,inter_assoc,inter_eq_right.mpr hK]
  have hDiff : UniqueDiffOn ℝ D := by
    obtain ⟨O,hO,hDO⟩ := hOpen
    rw [hDO,inter_comm]
    exact (gtContU_uniqueDiff_kM hu hb).inter hO
  refine {
    domain := D
    lapse := d.lapse
    radius := d.radius
    scalar := d.scalar
    sub := inter_subset_right
    relativeOpen := hOpen
    past := ⟨inter_subset_right,fun p hp q hq hrel => ⟨d.past.2 p hp.1 q (hK hq) hrel,hq⟩⟩
    contains := fun _ hp => ⟨d.contains (hData hp),hDataK hp⟩
    solution := Model2.isDoubleNullSolution_mono d.solution inter_subset_left hDiff
    data := ⟨d.data.1.mono hData,d.data.2.1.mono hData,d.data.2.2.mono hData⟩
    positive := fun p hp => d.positive p hp.1
    centre := ?_ }
  intro p hp
  obtain ⟨hr,hv,hΩ,hφ⟩ := d.centre p ⟨hp.1.1,hp.2⟩
  have hrd := d.solution.2.2.2.1.differentiableOn (by norm_num) p hp.1.1
  rw [← Model2.partialV_subset inter_subset_left hDiff hp.1 hrd] at hv
  exact ⟨hr,hv,hΩ,hφ⟩

/-- GT-CONT §2.9 and GT-32. A closed outgoing reparametrization of a
mixed backward development preserves its attained past and its prescribed
data. Fixing the centre interval preserves the normalized central rows. -/
noncomputable def bnasm_pullbackMixedDevelopment {Λ uIn t b : ℝ}
    {χ χi a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hb : t < b)
    (hχ : DoubleNull.IsIncrDiffeoOn 4 χ χi (Icc uIn b) (Icc (χ uIn) (χ b)))
    (hCentre : EqOn χ id (Icc uIn t))
    (d : BackwardDevelopment 3 Λ (kM uIn t (χ b)) (dataM uIn t (χ b))
      centerLine a Ωd rd φd) :
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    BackwardDevelopment 3 Λ (kM uIn t b) (dataM uIn t b) centerLine a
      (fun p => Ωd (F p) * derivWithin χ (Icc uIn b) p.2) (rd ∘ F) (φd ∘ F) := by
  intro F
  let J := Icc uIn b
  let K := kM uIn t b
  let D := K ∩ F ⁻¹' d.domain
  let O := fun p => d.lapse (F p) * derivWithin χ J p.2
  let R := d.radius ∘ F
  let P := d.scalar ∘ F
  have hIn (p : ℝ × ℝ) (hp : p ∈ K) : p.1 ∈ Icc uIn t ∧ p.2 ∈ J :=
    ⟨⟨hp.1,hp.2.1⟩,hp.1.trans hp.2.2.1,hp.2.2.2⟩
  have hSub : Icc uIn t ⊆ J := Icc_subset_Icc_right hb.le
  have hχu : χ uIn = uIn := hCentre ⟨le_rfl,hu.le⟩
  have hMap : MapsTo F K (kM uIn t (χ b)) := by
    intro p hp
    refine ⟨hp.1,hp.2.1,?_,(hχ.mapsTo (hIn p hp).2).2⟩
    simpa only [hCentre (hIn p hp).1,id_eq] using
      hχ.strictMonoOn.monotoneOn (hSub (hIn p hp).1) (hIn p hp).2 hp.2.2.1
  have hData : MapsTo F (dataM uIn t b) (dataM uIn t (χ b)) := by
    intro p hp
    rcases hp with hp | hp
    · have hpv : p.2 ∈ Icc uIn t := by rw [← hp.1]; exact hp.2
      exact Or.inl ⟨hp.1.trans (hCentre hpv).symm,hp.2⟩
    · have hα : χ t = t := hCentre ⟨hu.le,le_rfl⟩
      have hmono := hχ.strictMonoOn.monotoneOn ⟨hu.le,hb.le⟩ ⟨hu.le.trans hp.2.1,hp.2.2⟩ hp.2.1
      exact Or.inr ⟨hp.1,hα ▸ hmono,(hχ.mapsTo ⟨hu.le.trans hp.2.1,hp.2.2⟩).2⟩
  have hDataK : dataM uIn t b ⊆ K := by
    rintro p (hp | hp)
    · exact ⟨hp.2.1,hp.2.2,hp.1.le,hp.1.ge.trans (hp.2.2.trans hb.le)⟩
    · exact ⟨hu.le.trans hp.1.ge,hp.1.le,hp.1.le.trans hp.2.1,hp.2.2⟩
  have hRep : DoubleNull.IsNullReparam 4 id id χ χi (Icc uIn t) (Icc uIn t)
      J (Icc (χ uIn) (χ b)) D d.domain := by
    refine ⟨(RrChainD.strip2G_mixedRectangleReparam hu hχ).hf,hχ,
      fun p hp => hIn p hp.1,?_⟩
    ext p
    constructor
    · intro hp
      have hK := d.sub hp
      have hpu : p.1 ∈ Icc uIn t := ⟨hK.1,hK.2.1⟩
      have hpv : p.2 ∈ Icc (χ uIn) (χ b) := ⟨by rw [hχu]; exact hK.1.trans hK.2.2.1,hK.2.2.2⟩
      have hInv := hχ.rightInvOn hpv
      refine ⟨(p.1,χi p.2),⟨⟨hK.1,hK.2.1,?_,(hχ.mapsTo_inv hpv).2⟩,?_⟩,Prod.ext rfl hInv⟩
      · apply (hχ.strictMonoOn.le_iff_le (hSub hpu) (hχ.mapsTo_inv hpv)).mp
        rw [hCentre hpu,hInv]
        exact hK.2.2.1
      · change (p.1,χ (χi p.2)) ∈ d.domain
        rwa [hInv]
    · rintro ⟨p,hp,rfl⟩
      exact hp.2
  have hId (u : ℝ) (hm : u ∈ Icc uIn t) : derivWithin id (Icc uIn t) u = 1 :=
    (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Icc hu _ hm)
  have hLapse (p : ℝ × ℝ) (hp : p ∈ D) :
      d.lapse (id p.1,χ p.2) = O p /
        (derivWithin id (Icc uIn t) p.1 * derivWithin χ J p.2) := by
    rw [hId _ (hIn p hp.1).1,one_mul,mul_div_cancel_right₀ _
      (hχ.derivWithin_pos (by norm_num) (hIn p hp.1).2).ne']
    rfl
  have hSol : IsDoubleNullSolution 3 Λ D O R P :=
    (DoubleNull.isDoubleNullSolution_reparam_iff hRep (fun _ _ => rfl) (fun _ _ => rfl) hLapse).mp d.solution
  have hOpen : ∃ E, IsOpen E ∧ D = E ∩ K := by
    obtain ⟨E,hE,hd⟩ := d.relativeOpen
    have hCont : ContinuousOn F K := continuous_fst.continuousOn.prodMk
      (hχ.contDiffOn.continuousOn.comp continuous_snd.continuousOn (fun p hp => (hIn p hp).2))
    have heq : D = K ∩ F ⁻¹' E := by
      ext p
      exact ⟨fun hp => ⟨hp.1,(hd ▸ hp.2).1⟩,fun hp => ⟨hp.1,hd.symm ▸ ⟨hp.2,hMap hp.1⟩⟩⟩
    have hRel : IsOpen ((fun p : K => F p) ⁻¹' E) :=
      hE.preimage (continuousOn_iff_continuous_domRestrict.mp hCont)
    obtain ⟨G,hG,hEq⟩ := isOpen_induced_iff.mp hRel
    refine ⟨G,hG,?_⟩
    rw [heq]
    ext p
    constructor
    · intro hp
      exact ⟨show (⟨p,hp.1⟩ : K) ∈ Subtype.val ⁻¹' G from hEq.symm ▸ hp.2,hp.1⟩
    · intro hp
      exact ⟨hp.2,show (⟨p,hp.2⟩ : K) ∈ (fun q : K => F q) ⁻¹' E from hEq ▸ hp.1⟩
  refine {
    domain := D
    lapse := O
    radius := R
    scalar := P
    sub := inter_subset_left
    relativeOpen := hOpen
    past := ?_
    contains := fun p hp => ⟨hDataK hp,d.contains (hData hp)⟩
    solution := hSol
    data := ⟨fun p hp => congrArg (fun z => z * derivWithin χ J p.2) (d.data.1 (hData hp)),
      fun _ hp => d.data.2.1 (hData hp),fun _ hp => d.data.2.2 (hData hp)⟩
    positive := ?_
    centre := ?_ }
  · refine ⟨inter_subset_left,fun p hp q hq hrel => ⟨hq,d.past.2 (F p) hp.2 (F q) (hMap hq) ⟨hrel.1,?_⟩⟩⟩
    exact hχ.strictMonoOn.monotoneOn (hIn q hq).2 (hIn p hp.1).2 hrel.2
  · intro p hp hn
    apply d.positive _ hp.2
    intro h
    apply hn
    have hp₁ := (hIn p hp.1).1
    exact hχ.strictMonoOn.injOn (hSub hp₁) (hIn p hp.1).2 ((hCentre hp₁).trans h)
  · intro p hp
    have hpu := (hIn p hp.1.1).1
    have hpv : p.2 ∈ Icc uIn t := by rw [← hp.2]; exact hpu
    have hF : F p = p := Prod.ext rfl (hCentre hpv)
    obtain ⟨hr,hV,hO,hP⟩ := d.centre (F p) ⟨hp.1.2,hF.symm ▸ hp.2⟩
    have hJ : derivWithin χ J p.2 = 1 := by
      rw [← ((hχ.hasDerivWithinAt (by norm_num) (hSub hpv)).mono hSub).derivWithin
          (uniqueDiffOn_Icc hu _ hpv),derivWithin_congr hCentre (hCentre hpv),hId _ hpv]
    have hV' := (DoubleNull.partials_r_of_reparam (r := R) hRep.symm (by norm_num)
      d.solution.2.1 (d.solution.2.2.2.1.of_le (by norm_num))
      (fun q hq => congrArg d.radius (hRep.mem hq).2.1) hp.1.2).2
    change partialV D R (p.1,χi (χ p.2)) =
      derivWithin χ J (χi (χ p.2)) * partialV d.domain d.radius (F p) at hV'
    rw [hχ.leftInvOn (hSub hpv),hJ,hV,one_mul] at hV'
    exact ⟨hr,by simpa only [Prod.eta] using hV',by simp only [O,hJ,mul_one,hO],hP⟩

end CriticalCollapse.BnChainA
