module

public import CriticalCollapse.Proofs.LocRi191.ErrorRegularity
public import CriticalCollapse.Proofs.LocRi191.QuotientBounds
public import CriticalCollapse.Proofs.GarfProv.Solves
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull CentreExt GarfExact

/-- Graph node RIA-IE: the exact centre values and
first jets needed for the integration follow from the frozen centre-data
predicate and the same-datum Garfinkle triple. -/
theorem riaIe_source_centre {D : Set (ℝ × ℝ)} {u v Λ c : ℝ} (huv : u < v)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D) :
    let f := fun q => φ q-phi c q
    ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2) ∧ partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 := by
  intro f t ht
  have htd : (t,t) ∈ D := hsub ⟨ht.1,le_rfl,ht.2⟩
  have hc := hdata.2 (t,t) htd rfl
  have hrd := hs.2.2.2.1.differentiableOn (by norm_num) (t,t) htd
  have hdg : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t :=
    (uniqueDiffOn_Icc huv t ht).mono (fun s hs => hsub ⟨hs.1,le_rfl,hs.2⟩)
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0) hrd
    (fun s hs => (hdata.1 (s,s) hs).2.mpr rfl) hdg (hs.2.1 _ htd) htd
  rw [hc.1] at htan
  have hG := (GarfProv.explicit_center c).2 (t,t) (hD0 htd) rfl
  have hgD0 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hg : ContDiffOn ℝ 2 (phi c) D := hgD0.mono hD0
  have eU := Model2.partialU_subset hD0 hs.2.1 htd
    (hgD0.differentiableOn (by norm_num) _ (hD0 htd))
  have eV := Model2.partialV_subset hD0 hs.2.1 htd
    (hgD0.differentiableOn (by norm_num) _ (hD0 htd))
  refine ⟨(hdata.1 _ htd).2.mpr rfl,hc.1,by linarith,?_,?_⟩
  · change partialU D (fun q => φ q-phi c q) (t,t) = 0
    rw [partialU_sub (hs.2.1 _ htd)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) _ htd)
      (hg.differentiableOn (by norm_num) _ htd),eU,hc.2.2.1,hG.2.2.1,sub_self]
  · change partialV D (fun q => φ q-phi c q) (t,t) = 0
    rw [partialV_sub (hs.2.1 _ htd)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) _ htd)
      (hg.differentiableOn (by norm_num) _ htd),eV,hc.2.2.2.1,hG.2.2.2.1,sub_self]

/-- Graph node RIA-IE: the centre diagonal has
zero two-dimensional Lebesgue measure. -/
theorem riaIe_centre_volume_zero : volume (centerLine : Set (ℝ × ℝ)) = 0 := by
  have hm : MeasurableSet (centerLine : Set (ℝ × ℝ)) :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he : ∀ x : ℝ, Prod.mk x ⁻¹' (centerLine : Set (ℝ × ℝ)) = {x} := by
    intro x
    ext y
    simp [centerLine,eq_comm]
  simp only [he,measure_singleton,lintegral_zero]

/-- Graph node RIA-IE: all three radius quotients
used in the two source errors are bounded on the punctured triangle. -/
theorem riaIe_source_quotients {D : Set (ℝ × ℝ)} {u v Λ c : ℝ} (huv : u < v)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D) :
    ∃ M > 0, ∀ p ∈ centreTriangle u v, p.1 < p.2 →
      |partialV D r p-1/2|/r p ≤ M ∧ |partialU D r p+1/2|/r p ≤ M ∧
        |r p-radius p|/(r p*radius p) ≤ M := by
  have hc := riaIe_source_centre huv hs hdata hD0 hsub
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  have hz : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 :=
    fun t ht => ⟨(hc t ht).1,(hc t ht).2.1⟩
  have hpos : ∀ p ∈ centreTriangle u v, p.1 < p.2 → 0 < r p := by
    intro p hp hoff
    have hh := hdata.1 p (hsub hp)
    exact lt_of_le_of_ne hh.1 (Ne.symm (fun he => hoff.ne (hh.2.mp he)))
  obtain ⟨P,hP,hPb⟩ := riaIe_first_quotient_bounded huv.le hs.2.1 hr1
    (f := fun q => partialV D r q-1/2)
    ((contDiffOn_partialV (n := 1) hr2 hs.2.1).sub contDiffOn_const) hsub hz
    (fun t ht => by rw [(hc t ht).2.1]; ring) hpos
  obtain ⟨Q,hQ,hQb⟩ := riaIe_first_quotient_bounded huv.le hs.2.1 hr1
    (f := fun q => partialU D r q+1/2)
    ((contDiffOn_partialU (n := 1) hr2 hs.2.1).add contDiffOn_const) hsub hz
    (fun t ht => by rw [(hc t ht).2.2.1]; ring) hpos
  have hrG : ContDiffOn ℝ 2 radius D := by
    change ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (p.2-p.1)/2) D
    fun_prop
  obtain ⟨R,hR,hRb⟩ := riaIe_second_quotient_bounded huv.le hs.2.1 hr1 (hr2.sub hrG)
    hsub hz (by
      intro t ht
      have htd : (t,t) ∈ D := hsub ⟨ht.1,le_rfl,ht.2⟩
      refine ⟨by simp only [(hc t ht).1,radius,sub_self,zero_div],?_⟩
      have hv : partialV D radius (t,t) = 1/2 := by
        simpa [Jet] using partialV_eq_of_hasFDerivWithinAt
          (garfExact_radius_jet (t,t)).hasFDerivWithinAt (hs.2.1 _ htd)
      rw [partialV_sub (hs.2.1 _ htd)
        (hr2.differentiableOn (by norm_num) _ htd) (hrG.differentiableOn (by norm_num) _ htd),
        (hc t ht).2.1,hv,sub_self]) hpos
  refine ⟨P+Q+R+1,by positivity,fun p hp hoff => ?_⟩
  exact ⟨(hPb p hp hoff).trans (by linarith),
    (hQb p hp hoff).trans (by linarith),(hRb p hp hoff).trans (by linarith)⟩

/-- Graph node RIA-IE: the integrated
energy inequality, vanishing boundary fluxes, bounded error and dissipation
integrands, and the null measure of Gamma. Constants here are qualitative
bounds on this fixed compact triangle, not the uniform constants of RIA-ES. -/
theorem riaIe {D : Set (ℝ × ℝ)} {u v Λ c : ℝ} (huv : u < v)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D) :
    let f := fun q => φ q-phi c q
    let a := partialU D f
    let b := partialV D f
    ((∫ t in u..v, (b (u,t))^2) + ∫ s in u..v, (a (s,v))^2 ≤
      ∫ s in u..v, ∫ t in s..v, (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|)) ∧
    (∀ t ∈ Icc u v, a (t,t) = 0 ∧ b (t,t) = 0) ∧
    (∃ M > 0, ∀ p ∈ centreTriangle u v,
      |riaErrorI D r f p| ≤ M ∧ |riaErrorII D r f c p| ≤ M ∧
        |(a p-b p)^2/(2*r p)| ≤ M) ∧
    (∃ M > 0, ∀ p ∈ centreTriangle u v, p.1 < p.2 →
      |partialV D r p-1/2|/r p ≤ M ∧ |partialU D r p+1/2|/r p ≤ M ∧
        |r p-radius p|/(r p*radius p) ≤ M) ∧
    volume (centreTriangle u v ∩ centerLine) = 0 := by
  intro f a b
  let T := centreTriangle u v
  let J := fun q => partialV D (fun p => (a p)^2) q - partialU D (fun p => (b p)^2) q
  let Z := fun q => (a q-b q)^2/(2*r q)
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hc := riaIe_source_centre huv hs hdata hD0 hsub
  have hj : ∀ t ∈ Icc u v, a (t,t) = 0 ∧ b (t,t) = 0 :=
    fun t ht => (hc t ht).2.2.2
  have hpos : ∀ p ∈ T, p.1 < p.2 → 0 < r p := by
    intro p hp hoff
    have hh := hdata.1 p (hsub hp)
    exact lt_of_le_of_ne hh.1 (Ne.symm (fun hz => hoff.ne (hh.2.mp hz)))
  have herrors := riaIe_errors_continuous c hs.2.1 hD0 hr hf hsub hc hpos
  have hA : ContDiffOn ℝ 1 (fun p => (a p)^2) D :=
    (contDiffOn_partialU (n := 1) hf hs.2.1).pow 2
  have hB : ContDiffOn ℝ 1 (fun p => (b p)^2) D :=
    (contDiffOn_partialV (n := 1) hf hs.2.1).pow 2
  have hJ : ContinuousOn J T :=
    ((contDiffOn_partialV (n := 0) hA hs.2.1).continuousOn.sub
      (contDiffOn_partialU (n := 0) hB hs.2.1).continuousOn).mono hsub
  have hid : ∀ p ∈ T, J p+Z p = riaErrorI D r f p+riaErrorII D r f c p := by
    intro p hp
    have hd := hsub hp
    by_cases he : p.1 = p.2
    · have hpt : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hjp := hj p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩
      have ha : a p = 0 := hpt ▸ hjp.1
      have hb : b p = 0 := hpt ▸ hjp.2
      have hv := partialV_sq (hs.2.1 p hd) (differentiableWithinAt_partialU hf hs.2.1 hd)
      have hu := partialU_sq (hs.2.1 p hd) (differentiableWithinAt_partialV hf hs.2.1 hd)
      dsimp only [J,Z,riaErrorI,riaErrorII,GarfR.energyErrorI,GarfR.energyErrorII]
      rw [hv,hu]
      dsimp only [a,b] at ha hb ⊢
      simp [ha,hb]
    · have hi := GarfR2.riaEi_root hs.2.1 hD0 c (hr.of_le (by norm_num)) hs.2.2.2.2.1
        (fun t ht => (hdata.1 (t,t) ht).2.mpr rfl)
        (fun p hp => (hs.2.2.2.2.2.2 p hp).1) hd
        (closure_mono (interior_mono hsub) (mem_closure_interior_centreTriangle huv hp))
        (hpos p hp (lt_of_le_of_ne hp.2.1 he))
      exact hi.1
  have hZ : ContinuousOn Z T :=
    ((herrors.1.add herrors.2).sub hJ).congr (fun p hp => by
      change Z p = riaErrorI D r f p+riaErrorII D r f c p-J p
      linarith [hid p hp])
  have hS : ContinuousOn (fun p => |riaErrorI D r f p|+|riaErrorII D r f c p|) T :=
    herrors.1.abs.add herrors.2.abs
  have hpoint : ∀ p ∈ T, J p ≤ |riaErrorI D r f p|+|riaErrorII D r f c p| := by
    intro p hp
    have hn : 0 ≤ Z p := div_nonneg (sq_nonneg _) (by
      have hh := (hdata.1 p (hsub hp)).1
      positivity)
    linarith [hid p hp,le_abs_self (riaErrorI D r f p),le_abs_self (riaErrorII D r f c p)]
  refine ⟨?_,hj,?_,riaIe_source_quotients huv hs hdata hD0 hsub,measure_mono_null inter_subset_right riaIe_centre_volume_zero⟩
  · rw [riaIe_energy_divergence hs.2.1 hf huv.le hsub hj]
    apply intervalIntegral.integral_mono_on huv.le (riaIe_inner_integrable huv.le hJ)
      (riaIe_inner_integrable huv.le hS)
    intro s hsI
    have hm : MapsTo (fun t => (s,t)) (Icc s v) T :=
      fun t ht => ⟨hsI.1,ht.1,ht.2⟩
    exact intervalIntegral.integral_mono_on hsI.2
      ((hJ.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsI.2)
      ((hS.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsI.2)
      (fun t ht => hpoint (s,t) (hm ht))
  · obtain ⟨M₁,hM₁⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn herrors.1
    obtain ⟨M₂,hM₂⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn herrors.2
    obtain ⟨M₃,hM₃⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn hZ
    refine ⟨|M₁|+|M₂|+|M₃|+1,by positivity,fun p hp => ?_⟩
    have h1 : |riaErrorI D r f p| ≤ M₁ := by simpa only [Real.norm_eq_abs] using hM₁ p hp
    have h2 : |riaErrorII D r f c p| ≤ M₂ := by simpa only [Real.norm_eq_abs] using hM₂ p hp
    have h3 : |Z p| ≤ M₃ := by simpa only [Real.norm_eq_abs] using hM₃ p hp
    exact ⟨by linarith [le_abs_self M₁,abs_nonneg M₂,abs_nonneg M₃],
      by linarith [le_abs_self M₂,abs_nonneg M₁,abs_nonneg M₃],
      by linarith [le_abs_self M₃,abs_nonneg M₁,abs_nonneg M₂]⟩

/-- Graph node RIA-IE, full closed-triangle
export including u=v. All source clauses are stated directly, with the original
domain's within derivatives and no bootstrap or integrability premise. -/
theorem riaIe_root {D : Set (ℝ × ℝ)} {u v Λ c : ℝ} (huv : u ≤ v)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D) :
    let f := fun q => φ q-phi c q
    let a := partialU D f
    let b := partialV D f
    ((∫ t in u..v, (b (u,t))^2) + ∫ s in u..v, (a (s,v))^2 ≤
      ∫ s in u..v, ∫ t in s..v, (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|)) ∧
    (∀ t ∈ Icc u v, a (t,t) = 0 ∧ b (t,t) = 0) ∧
    (∃ M > 0, ∀ p ∈ centreTriangle u v,
      |riaErrorI D r f p| ≤ M ∧ |riaErrorII D r f c p| ≤ M ∧
        |(a p-b p)^2/(2*r p)| ≤ M) ∧
    (∃ M > 0, ∀ p ∈ centreTriangle u v, p.1 < p.2 →
      |partialV D r p-1/2|/r p ≤ M ∧ |partialU D r p+1/2|/r p ≤ M ∧
        |r p-radius p|/(r p*radius p) ≤ M) ∧
    volume (centreTriangle u v ∩ centerLine) = 0 := by
  rcases lt_or_eq_of_le huv with hlt | heq
  · exact riaIe hlt hs hdata hD0 hsub
  subst v
  intro f a b
  have htd : (u,u) ∈ D := hsub ⟨le_rfl,le_rfl,le_rfl⟩
  have hc := hdata.2 (u,u) htd rfl
  have hG := (GarfProv.explicit_center c).2 (u,u) (hD0 htd) rfl
  have hgD0 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hg := hgD0.mono hD0
  have eU := Model2.partialU_subset hD0 hs.2.1 htd
    (hgD0.differentiableOn (by norm_num) _ (hD0 htd))
  have eV := Model2.partialV_subset hD0 hs.2.1 htd
    (hgD0.differentiableOn (by norm_num) _ (hD0 htd))
  have ha : a (u,u) = 0 := by
    change partialU D (fun q => φ q-phi c q) (u,u) = 0
    rw [partialU_sub (hs.2.1 _ htd)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) _ htd)
      (hg.differentiableOn (by norm_num) _ htd),eU,hc.2.2.1,hG.2.2.1,sub_self]
  have hb : b (u,u) = 0 := by
    change partialV D (fun q => φ q-phi c q) (u,u) = 0
    rw [partialV_sub (hs.2.1 _ htd)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) _ htd)
      (hg.differentiableOn (by norm_num) _ htd),eV,hc.2.2.2.1,hG.2.2.2.1,sub_self]
  have hpEq : ∀ p ∈ centreTriangle u u, p = (u,u) := by
    intro p hp
    apply Prod.ext <;> dsimp only <;> linarith [hp.1,hp.2.1,hp.2.2]
  have hI : riaErrorI D r f (u,u) = 0 := by
    change GarfR.energyErrorI (r (u,u)) (a (u,u)) (b (u,u)) _ _ = 0
    simp [GarfR.energyErrorI,ha,hb]
  have hII : riaErrorII D r f c (u,u) = 0 := by
    change GarfR.energyErrorII (a (u,u)) (b (u,u)) _ _ _ _ = 0
    simp [GarfR.energyErrorII,ha,hb]
  refine ⟨by simp,?_,⟨1,by norm_num,?_⟩,⟨1,by norm_num,?_⟩,
    measure_mono_null inter_subset_right riaIe_centre_volume_zero⟩
  · intro t ht
    have htEq : t = u := le_antisymm ht.2 ht.1
    subst t
    exact ⟨ha,hb⟩
  · intro p hp
    rw [hpEq p hp]
    simp [hI,hII,ha,hb]
  · intro p hp hoff
    have he := hpEq p hp
    rw [he] at hoff
    exact (lt_irrefl u hoff).elim

end CriticalCollapse.LocRi191
