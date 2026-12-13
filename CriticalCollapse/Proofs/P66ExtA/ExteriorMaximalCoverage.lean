module

public import CriticalCollapse.Proofs.P66ExtA.ExteriorSeamPasting

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set Geom LocRi191
set_option autoImplicit false

/-- Graph node P66-APP (P66-BOOTSTRAP §0.3 and P66-CORNER C2).
Once the actual mixed development reaches the left endpoint of the
seam, backward closure supplies the entire lower portion. A
full-width rectangle solution with the prescribed outgoing data and
transported seam jets then extends the mixed development to the full
ambient chart. Mixed overlap uniqueness and maximality give actual
coverage and identify the three exterior fields and the within jets
used by the exterior size estimates. -/
theorem exteriorMaximalCoverage_of_matchedJets
    {a b lo seam top Λ : ℝ} (hab : a < b) (hb : b < seam) (hW : seam < top) (hΛ : Λ < 0)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b top) (dataM a b top) centerLine c Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d) (hlo : lo < seam)
    (hstrip : (Icc a b ×ˢ Icc lo seam) ⊆ d.domain)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hR : IsDoubleNullSolution 3 Λ (kR a b seam top) Ω r φ)
    (hpos : ∀ p ∈ kR a b seam top, 0 < r p)
    (hout : ∀ w ∈ Icc seam top, Ω (b,w) = Ωd (b,w) ∧ r (b,w) = rd (b,w) ∧
      φ (b,w) = φd (b,w))
    (hlapse : ∀ j ≤ 3, ∀ u ∈ Icc a b,
      ((partialV (Icc a b ×ˢ Icc lo seam))^[j] (fun p => Real.log (d.lapse p))) (u,seam) =
      ((partialV (kR a b seam top))^[j] (fun p => Real.log (Ω p))) (u,seam))
    (hrad : ∀ j ≤ 4, ∀ u ∈ Icc a b,
      ((partialV (Icc a b ×ˢ Icc lo seam))^[j] d.radius) (u,seam) =
      ((partialV (kR a b seam top))^[j] r) (u,seam))
    (hscalar : ∀ j ≤ 3, ∀ u ∈ Icc a b,
      ((partialV (Icc a b ×ˢ Icc lo seam))^[j] d.scalar) (u,seam) =
      ((partialV (kR a b seam top))^[j] φ) (u,seam)) :
    d.domain = kM a b top ∧
    kR a b seam top ⊆ d.domain ∧ EqOn d.lapse Ω (kR a b seam top) ∧
    EqOn d.radius r (kR a b seam top) ∧ EqOn d.scalar φ (kR a b seam top) ∧
    (∀ j ≤ 3, EqOn ((partialV d.domain)^[j] d.scalar)
      ((partialV (kR a b seam top))^[j] φ) (kR a b seam top)) ∧
    (∀ j ≤ 3, EqOn ((partialV d.domain)^[j] (fun p => Real.log (d.lapse p)))
      ((partialV (kR a b seam top))^[j] (fun p => Real.log (Ω p))) (kR a b seam top)) ∧
    (∀ j ≤ 4, EqOn ((partialV d.domain)^[j] d.radius)
      ((partialV (kR a b seam top))^[j] r) (kR a b seam top)) ∧
    (∀ j < 3, EqOn (partialU d.domain ((partialV d.domain)^[j] d.scalar))
      (partialU (kR a b seam top) ((partialV (kR a b seam top))^[j] φ))
      (kR a b seam top)) ∧
    EqOn (partialU d.domain d.radius) (partialU (kR a b seam top) r)
      (kR a b seam top) := by
  let S := kM a b seam
  let R := kR a b seam top
  let K := kM a b top
  have hSK : S ⊆ K := fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hW.le⟩
  have hRK : R ⊆ K := fun _ hp => ⟨hp.1.1,hp.1.2,
    (hp.1.2.trans hb.le).trans hp.2.1,hp.2.2⟩
  have hunion : S ∪ R = K := by
    apply Subset.antisymm (union_subset hSK hRK)
    intro p hp
    by_cases h : p.2 ≤ seam
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,le_of_not_ge h,hp.2.2.2⟩
  have hstrip0 : ∀ u ∈ Icc a b, (u,seam) ∈ Icc a b ×ˢ Icc lo seam :=
    fun u hu => ⟨hu,hlo.le,le_rfl⟩
  have hseam := hstrip (hstrip0 a ⟨le_rfl,hab.le⟩)
  have hstripU := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hlo)
  have hSD : S ⊆ d.domain :=
    fun p hp => d.past.2 (a,seam) hseam p (hSK hp) ⟨hp.1,hp.2.2.2⟩
  have hS := gtContU_uniqueDiff_kM hab hb
  have hs := Model2.isDoubleNullSolution_mono d.solution hSD hS
  have hlogD : ContDiffOn ℝ 3 (fun p => Real.log (d.lapse p)) d.domain :=
    d.solution.2.2.1.log (fun p hp => (d.solution.2.2.2.2.2.1 p hp).ne')
  have hlogR : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) R :=
    hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')
  have hS0 : ∀ u ∈ Icc a b, (u,seam) ∈ S :=
    fun u hu => ⟨hu.1,hu.2,hu.2.trans hb.le,le_rfl⟩
  have htrans {f : ℝ × ℝ → ℝ} {k : ℕ} (hreg : ContDiffOn ℝ k f d.domain) :
      ∀ j ≤ k, ∀ u ∈ Icc a b, ((partialV S)^[j] f) (u,seam) =
        ((partialV (Icc a b ×ˢ Icc lo seam))^[j] f) (u,seam) := by
    intro j hj u hu
    exact (exterior_iterate_partialV_subset hSD hS d.solution.2.1 hreg j hj
      (hS0 u hu)).trans (exterior_iterate_partialV_subset hstrip hstripU d.solution.2.1
      hreg j hj (hstrip0 u hu)).symm
  obtain ⟨L,eLS,eLR,hL⟩ := exteriorSeam_pasteField hab hb hW (hlogD.mono hSD) hlogR
    (fun j hj u hu => (htrans hlogD j hj u hu).trans (hlapse j hj u hu))
  obtain ⟨F,eFS,eFR,hF⟩ := exteriorSeam_pasteField hab hb hW hs.2.2.2.1 hR.2.2.2.1
    (fun j hj u hu => (htrans d.solution.2.2.2.1 j hj u hu).trans (hrad j hj u hu))
  obtain ⟨P,ePS,ePR,hP⟩ := exteriorSeam_pasteField hab hb hW hs.2.2.2.2.1 hR.2.2.2.2.1
    (fun j hj u hu => (htrans d.solution.2.2.2.2.1 j hj u hu).trans (hscalar j hj u hu))
  let E := fun p => Real.exp (L p)
  have eES : EqOn E d.lapse S := fun p hp => by
    change Real.exp (L p) = d.lapse p
    rw [eLS hp,Real.exp_log (hs.2.2.2.2.2.1 p hp)]
  have eER : EqOn E Ω R := fun p hp => by
    change Real.exp (L p) = Ω p
    rw [eLR hp,Real.exp_log (hR.2.2.2.2.2.1 p hp)]
  have hsol : IsDoubleNullSolution 3 Λ K E F P := by
    change ContDiffOn ℝ 3 L K at hL
    change ContDiffOn ℝ 4 F K at hF
    change ContDiffOn ℝ 3 P K at hP
    rw [← hunion] at hL hF hP ⊢
    exact B0ChainA.glue_solution_of_field_agreement hs hR
      ⟨eES,eFS,ePS⟩ ⟨eER,eFR,ePR⟩ hL.exp hF hP
  have hA : dataM a b top ⊆ K := by
    rintro p (⟨he,ha,hb'⟩ | ⟨he,hv⟩)
    · exact ⟨ha,hb',he.le,he.ge.trans (hb'.trans (hb.le.trans hW.le))⟩
    · exact ⟨he ▸ hab.le,he.le,he ▸ hv.1,hv.2⟩
  have hd : ∀ p ∈ dataM a b top, E p = Ωd p ∧ F p = rd p ∧ P p = φd p := by
    intro p hp
    have hpK := hA hp
    by_cases h : p.2 ≤ seam
    · have hpS : p ∈ S := ⟨hpK.1,hpK.2.1,hpK.2.2.1,h⟩
      exact ⟨(eES hpS).trans (d.data.1 hp),(eFS hpS).trans (d.data.2.1 hp),
        (ePS hpS).trans (d.data.2.2 hp)⟩
    · have hpR : p ∈ R := ⟨⟨hpK.1,hpK.2.1⟩,le_of_not_ge h,hpK.2.2.2⟩
      have hpB : p.1 = b := by
        rcases hp with ⟨he,_,_⟩ | hp
        · exact (h (he.ge.trans (hpK.2.1.trans hb.le))).elim
        · exact hp.1
      have he : (b,p.2) = p := Prod.ext hpB.symm rfl
      obtain ⟨hΩ,hr,hφ⟩ := he ▸ hout p.2 hpR.2
      exact ⟨(eER hpR).trans hΩ,(eFR hpR).trans hr,(ePR hpR).trans hφ⟩
  let e : BackwardDevelopment 3 Λ (kM a b top) (dataM a b top) centerLine c Ωd rd φd := {
    domain := K, lapse := E, radius := F, scalar := P,
    sub := Subset.rfl,
    relativeOpen := ⟨univ,isOpen_univ,by simp [K]⟩,
    past := ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩,
    contains := hA,
    solution := hsol,
    data := ⟨fun p hp => (hd p hp).1,fun p hp => (hd p hp).2.1,fun p hp => (hd p hp).2.2⟩,
    positive := by
      intro p hp hn
      rw [← hunion] at hp
      rcases hp with hp | hp
      · rw [eFS hp]; exact d.positive p (hSD hp) hn
      · rw [eFR hp]; exact hpos p hp,
    centre := by
      rintro p ⟨hp,hc⟩
      have he : p.1 = p.2 := hc
      have hpS : p ∈ S := ⟨hp.1,hp.2.1,hp.2.2.1,he.ge.trans (hp.2.1.trans hb.le)⟩
      have hdc := d.centre p ⟨hSD hpS,hc⟩
      have hdu := Model2.partialV_subset hSD hS hpS
        (d.solution.2.2.2.1.differentiableOn (by norm_num) p (hSD hpS))
      have heu := Model2.partialV_subset hSK hS hpS
        (hsol.2.2.2.1.differentiableOn (by norm_num) p hp)
      refine ⟨(eFS hpS).trans hdc.1,?_,(eES hpS).trans hdc.2.2.1,
        (ePS hpS).trans hdc.2.2.2⟩
      rw [← heu,DoubleNull.partialV_congr eFS hpS,hdu]
      exact hdc.2.1 }
  have hov := gtContU_mixed_overlap hΛ d e
  have hin : d.domain ⊆ e.domain := d.sub
  have ee : e.domain = d.domain := hmax e hin
    (fun p hp => hov.1 ⟨hp,hin hp⟩) (fun p hp => hov.2.1 ⟨hp,hin hp⟩)
    (fun p hp => hov.2.2 ⟨hp,hin hp⟩)
  have hRD : R ⊆ d.domain := fun p hp => ee ▸ hRK hp
  have eΩ : EqOn d.lapse Ω R := fun p hp => (hov.1 ⟨hRD hp,hRK hp⟩).trans (eER hp)
  have er : EqOn d.radius r R := fun p hp => (hov.2.1 ⟨hRD hp,hRK hp⟩).trans (eFR hp)
  have eφ : EqOn d.scalar φ R := fun p hp => (hov.2.2 ⟨hRD hp,hRK hp⟩).trans (ePR hp)
  have hRu : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  have transfer {f g : ℝ × ℝ → ℝ} {k : ℕ}
      (hfg : EqOn f g R) (hf : ContDiffOn ℝ k f d.domain) :
      ∀ j ≤ k, EqOn ((partialV d.domain)^[j] f) ((partialV R)^[j] g) R :=
    fun j hj => (exterior_iterate_partialV_subset hRD hRu d.solution.2.1 hf j hj).symm.trans
      (exterior_iterate_partialV_congr hfg j)
  have eφV := transfer eφ d.solution.2.2.2.2.1
  have erV := transfer er d.solution.2.2.2.1
  have eLV := transfer (fun p hp => congrArg Real.log (eΩ hp)) hlogD
  refine ⟨ee.symm,hRD,eΩ,er,eφ,eφV,eLV,erV,?_,?_⟩
  · intro j hj p hp
    have hjreg : ContDiffOn ℝ 1 ((partialV d.domain)^[j] d.scalar) d.domain :=
      Calc.contDiffOn_iterate_partialV d.solution.2.1 j 1
        (d.solution.2.2.2.2.1.of_le (by exact_mod_cast (show 1+j ≤ 3 by omega)))
    rw [← DoubleNull.partialU_congr (eφV j (Nat.le_of_lt hj)) hp]
    exact (Model2.partialU_subset hRD hRu hp
      (hjreg.differentiableOn one_ne_zero p (hRD hp))).symm
  · intro p hp
    rw [← DoubleNull.partialU_congr er hp]
    exact (Model2.partialU_subset hRD hRu hp
      (d.solution.2.2.2.1.differentiableOn (by norm_num) p (hRD hp))).symm

end CriticalCollapse.P66ExtA
