module

public import CriticalCollapse.Proofs.Rrx294.BondiJets
public import CriticalCollapse.Proofs.Rrx294.CommonRadius
public import CriticalCollapse.Proofs.RiiEps.BondiSliceIdentification
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section
namespace CriticalCollapse.RrChainD

open Set Gt36 BondiConv2 Rrx294

/-- RIIE2-CIN (RIIE2-CLOSE §7), restriction of the within-domain
incoming derivative to a fixed outgoing ray. -/
private theorem incoming_trace_derivative {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u t v s : ℝ} (h : DifferentiableOn ℝ f D)
    (hRay : MapsTo (fun x : ℝ => (x,v)) (Icc u t) D) (hs : s ∈ Icc u t) :
    HasDerivWithinAt (fun x => f (x,v)) (partialU D f (s,v)) (Icc u t) s := by
  have hline : HasDerivWithinAt (fun x : ℝ => (x,v)) ((1 : ℝ),0) (Icc u t) s :=
    (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
  exact (h _ (hRay hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hline hRay

/-- RIIE2-CIN (RIIE2-CLOSE §7), incoming ray estimate for paired
fields. The coefficient comes from the within-domain incoming partials
along the ray and the value at its terminal endpoint. -/
theorem strip2_pairedIncomingTrace {D₁ D₂ : Set (ℝ × ℝ)}
    {f₁ f₂ : ℝ × ℝ → ℝ} {u t w v scale M : ℝ} (hut : u ≤ t)
    (h₁ : DifferentiableOn ℝ f₁ D₁) (h₂ : DifferentiableOn ℝ f₂ D₂)
    (hRay₁ : MapsTo (fun s : ℝ => (s,w)) (Icc u t) D₁)
    (hRay₂ : MapsTo (fun s : ℝ => (s,v)) (Icc u t) D₂)
    (hTerminal : f₁ (t,w) = scale * f₂ (t,v))
    (hDeriv : ∀ s ∈ Icc u t,
      |partialU D₁ f₁ (s,w) - scale * partialU D₂ f₂ (s,v)| ≤ M) :
    |f₁ (u,w) - scale * f₂ (u,v)| ≤ M * (t-u) := by
  let F := fun s : ℝ => f₁ (s,w) - scale * f₂ (s,v)
  have hF (s : ℝ) (hs : s ∈ Icc u t) : HasDerivWithinAt F
      (partialU D₁ f₁ (s,w) - scale * partialU D₂ f₂ (s,v)) (Icc u t) s := by
    exact (incoming_trace_derivative h₁ hRay₁ hs).sub
      ((incoming_trace_derivative h₂ hRay₂ hs).const_mul scale)
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF
    (fun s hs => by simpa only [Real.norm_eq_abs] using hDeriv s hs)
    (convex_Icc u t) (show t ∈ Icc u t from ⟨hut,le_rfl⟩)
    (show u ∈ Icc u t from ⟨le_rfl,hut⟩)
  have ht : F t = 0 := sub_eq_zero.mpr hTerminal
  simpa only [Real.norm_eq_abs,ht,sub_zero,abs_of_nonpos (sub_nonpos.mpr hut),neg_sub,F]
    using hbound

/-- RIIE2-CIN (RIIE2-CLOSE §7), zeroth-order radius and scalar shifts
from the two remainder-free Bondi rows. The prescribed outgoing traces
supply the endpoint values on each pair of rays. -/
theorem strip2_terminalRadiusScalarShifts {D₁ D₂ : Set (ℝ × ℝ)}
    {r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ} {u t w v eps C eta alpha : ℝ}
    (hut : u ≤ t) (ht : t < 0) (hu : -1 ≤ u)
    (he : 0 ≤ eps) (hC : 0 ≤ C) (hEta : eta ≤ 2) (hWeight : 0 < 2-alpha-eta)
    (hr₁ : DifferentiableOn ℝ r₁ D₁) (hr₂ : DifferentiableOn ℝ r₂ D₂)
    (hφ₁ : DifferentiableOn ℝ φ₁ D₁) (hφ₂ : DifferentiableOn ℝ φ₂ D₂)
    (hRay₁ : MapsTo (fun s : ℝ => (s,w)) (Icc u t) D₁)
    (hRay₂ : MapsTo (fun s : ℝ => (s,v)) (Icc u t) D₂)
    (hrTerm : r₁ (t,w) = r₂ (t,v)) (hφTerm : φ₁ (t,w) = (1-eps) * φ₂ (t,v))
    (hγ : ∀ s ∈ Icc u t,
      |bondiGammabar D₁ r₁ (s,w) - bondiGammabar D₂ r₂ (s,v)| ≤ C * eps * |s|^(2-eta))
    (hφ : ∀ s ∈ Icc u t,
      |partialU D₁ φ₁ (s,w) - (1-eps) * partialU D₂ φ₂ (s,v)| ≤
        C * eps * |s|^(1-alpha-eta)) :
    |r₁ (u,w) - r₂ (u,v)| ≤ C * eps / 2 ∧
    |φ₁ (u,w) - (1-eps) * φ₂ (u,v)| ≤
      C * eps / (2-alpha-eta) := by
  have hLength : t-u ≤ 1 := by linarith
  have hTime (s : ℝ) (hs : s ∈ Icc u t) : 0 < |s| ∧ |s| ≤ 1 := by
    rw [abs_of_neg (hs.2.trans_lt ht)]
    constructor <;> linarith [hs.1,hs.2]
  have hRadius : |r₁ (u,w) - r₂ (u,v)| ≤ C * eps / 2 * (t-u) := by
    have hb (s : ℝ) (hs : s ∈ Icc u t) := hγ s hs
    have h := strip2_pairedIncomingTrace (scale := 1) hut hr₁ hr₂ hRay₁ hRay₂
      (by simpa only [one_mul] using hrTerm) (M := C * eps / 2) (by
        intro s hs
        simp only [one_mul]
        have hw : |s|^(2-eta) ≤ 1 := Real.rpow_le_one (abs_nonneg _) (hTime s hs).2 (by linarith)
        have hDiff := hb s hs
        unfold bondiGammabar at hDiff
        have hEq : -2 * partialU D₁ r₁ (s,w) - -2 * partialU D₂ r₂ (s,v) =
            -2 * (partialU D₁ r₁ (s,w) - partialU D₂ r₂ (s,v)) := by ring
        rw [hEq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hDiff
        linarith only [hDiff,mul_le_mul_of_nonneg_left hw (mul_nonneg hC he)])
    simpa only [one_mul] using h
  refine ⟨hRadius.trans (by nlinarith only [hLength,mul_nonneg hC he,
    mul_le_mul_of_nonneg_left hLength (show 0 ≤ C * eps / 2 by positivity)]),?_⟩
  let q := 2-alpha-eta
  let F := fun s : ℝ => φ₁ (s,w) - (1-eps) * φ₂ (s,v)
  let F' := fun s : ℝ => partialU D₁ φ₁ (s,w) - (1-eps) * partialU D₂ φ₂ (s,v)
  let P := fun s : ℝ => -(C * eps / q) * (-s)^q
  let P' := fun s : ℝ => C * eps * |s|^(1-alpha-eta)
  have hF (s : ℝ) (hs : s ∈ Icc u t) : HasDerivWithinAt F (F' s) (Icc u t) s :=
    (incoming_trace_derivative hφ₁ hRay₁ hs).sub
      ((incoming_trace_derivative hφ₂ hRay₂ hs).const_mul (1-eps))
  have hP (s : ℝ) (hs : s ∈ Icc u t) : HasDerivWithinAt P (P' s) (Icc u t) s := by
    have hs0 := hs.2.trans_lt ht
    have h := (((hasDerivAt_id s).neg.rpow_const
      (p := q) (Or.inl (neg_ne_zero.mpr hs0.ne))).const_mul (-(C * eps / q)))
    apply h.hasDerivWithinAt.congr_deriv
    dsimp [P']
    rw [abs_of_neg hs0, show 1-alpha-eta = q-1 by dsimp [q]; ring]
    field_simp [show q ≠ 0 from hWeight.ne']
  have hContF : ContinuousOn F (Icc u t) := fun s hs => (hF s hs).continuousWithinAt
  have hContP : ContinuousOn P (Icc u t) := fun s hs => (hP s hs).continuousWithinAt
  have hPlus := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u t) (hContP.add hContF)
    (fun s hs => ((hP s (interior_subset hs)).add (hF s (interior_subset hs))).mono interior_subset)
    (fun s hs => by have h := (abs_le.mp (hφ s (interior_subset hs))).1; dsimp [P', F']; linarith)
  have hMinus := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u t) (hContP.sub hContF)
    (fun s hs => ((hP s (interior_subset hs)).sub (hF s (interior_subset hs))).mono interior_subset)
    (fun s hs => by have h := (abs_le.mp (hφ s (interior_subset hs))).2; dsimp [P', F']; linarith)
  have huI : u ∈ Icc u t := ⟨le_rfl,hut⟩
  have htI : t ∈ Icc u t := ⟨hut,le_rfl⟩
  have hFt : F t = 0 := sub_eq_zero.mpr hφTerm
  have hbound : |F u| ≤ P t - P u := by
    have ha := hPlus huI htI hut
    have hb := hMinus huI htI hut
    change P u + F u ≤ P t + F t at ha
    change P u - F u ≤ P t - F t at hb
    rw [hFt] at ha hb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine hbound.trans ?_
  have hM : 0 ≤ C * eps / q := by positivity
  have hpow : (-u)^q ≤ 1 := by
    rw [← abs_of_neg (hut.trans_lt ht)]
    exact Real.rpow_le_one (abs_nonneg _) (hTime u huI).2 hWeight.le
  dsimp [P]
  linarith only [mul_nonneg hM (Real.rpow_nonneg (neg_nonneg.mpr ht.le) q),
    mul_le_mul_of_nonneg_left hpow hM]

/-- RIIE2-CIN ( C5), background scalar jets on the
negative strip are restrictions of the fixed whole-cone Bondi jets. -/
private theorem strip2_backgroundJetRestriction
    {S D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {u vEnd a b : ℝ}
    (hSub : S ⊆ D) (hInj : InjOn (bondiMap r) D) (hV : vEnd < 0) (hab : a < b)
    (hSmall : fixedUSlice S u = Icc vEnd 0)
    (hFull : fixedUSlice (bondiMap r '' D) u = Icc a b)
    (hMono : StrictMonoOn (fun v => r (u,v)) (Icc vEnd 0))
    (hr : DifferentiableOn ℝ r S)
    (hBg : ContDiffOn ℝ 3 (fun x => sourceBondiField D r φ (u,x)) (Icc a b)) :
    ∀ v ∈ Icc vEnd 0, ∀ j : ℕ, j ≤ 3 →
      sourceRadialJet S r φ j (u,v) = sourceRadialJet D r φ j (u,v) := by
  let rad := fun v => r (u,v)
  let f := fun x => sourceBondiField D r φ (u,x)
  let J := fixedUSlice (bondiMap r '' S) u
  have hLine : MapsTo (fun v : ℝ => (u,v)) (Icc vEnd 0) S := by
    intro v hv
    change v ∈ fixedUSlice S u
    rwa [hSmall]
  have hCont := hr.continuousOn.comp (show ContinuousOn (fun v : ℝ => (u,v)) _ by fun_prop) hLine
  have hJ : J = rad '' Icc vEnd 0 :=
    (RiiEps.fixed_u_bondi_image u).trans (congrArg _ hSmall)
  have hImage := hJ.trans (hCont.image_Icc_of_monotoneOn hV.le hMono.monotoneOn)
  have hEnds : rad vEnd < rad 0 := hMono ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV
  have hIncl : J ⊆ Icc a b := by
    rw [← hFull]
    intro x hx
    rcases hx with ⟨p,hp,heq⟩
    exact ⟨p,hSub hp,heq⟩
  have hEq : EqOn (fun x => sourceBondiField S r φ (u,x)) f J := by
    rw [hJ]
    rintro x ⟨v,hv,rfl⟩
    have h₁ := (hInj.mono hSub).leftInvOn_invFunOn (hLine hv)
    have h₂ := hInj.leftInvOn_invFunOn (hSub (hLine hv))
    change φ (Function.invFunOn (bondiMap r) S (bondiMap r (u,v))) =
      φ (Function.invFunOn (bondiMap r) D (bondiMap r (u,v)))
    rw [h₁,h₂]
  intro v hv j hj
  have hx : rad v ∈ J := hJ.symm ▸ mem_image_of_mem _ hv
  change iteratedDerivWithin j (fun x => sourceBondiField S r φ (u,x)) J (rad v) =
    iteratedDerivWithin j f (fixedUSlice (bondiMap r '' D) u) (rad v)
  rw [iteratedDerivWithin_congr hEq hx,hFull,hImage]
  exact RiiEps.radial_restriction_jets hEnds hab (hImage ▸ hIncl) hBg j hj _ (hImage ▸ hx)

/-- RIIE2-CIN (RIIE2-CLOSE §7, C5), fixed-cone
comparison on the full second-strip Bondi image. The prescribed outgoing
radius and scalar traces anchor the remainder-free rows. The scalar
comparison at orders one and two uses the complete strip comparison. -/
theorem strip2_fixedConeC2_fromTerminalTraces
    {D₁ S₂ D₂ : Set (ℝ × ℝ)} {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    {n : ℕ} {u t wEnd vEnd a b margin eps C B eta : ℝ} {pair : ℝ → ℝ}
    (hn : 4 ≤ n) (heta : eta ≤ 1/(4*(n : ℝ)))
    (hut : u ≤ t) (ht : t < 0) (hu : -1 ≤ u) (hw : |wEnd| ≤ 1)
    (he : 0 < eps) (he₁ : eps ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hab : a < b) (hmargin : C*eps/2 ≤ margin)
    (hr₁ : DifferentiableOn ℝ r₁ D₁) (hr₂ : DifferentiableOn ℝ r₂ S₂)
    (hφ₁ : DifferentiableOn ℝ φ₁ D₁) (hφ₂ : DifferentiableOn ℝ φ₂ S₂)
    (hInj₁ : InjOn (bondiMap r₁) D₁) (hInj₂ : InjOn (bondiMap r₂) D₂)
    (hSlice₁ : fixedUSlice D₁ u = Icc wEnd 0)
    (hSub : S₂ ⊆ D₂) (hvEnd : vEnd < 0) (hSmall : fixedUSlice S₂ u = Icc vEnd 0)
    (hMono : StrictMonoOn (fun v => r₂ (u,v)) (Icc vEnd 0))
    (hSlice₂ : fixedUSlice (bondiMap r₂ '' D₂) u = Icc a b)
    (hRay₁ : ∀ w ∈ Icc wEnd 0, MapsTo (fun s : ℝ => (s,w)) (Icc u t) D₁)
    (hRay₂ : ∀ w ∈ Icc wEnd 0, MapsTo (fun s : ℝ => (s,pair w)) (Icc u t) S₂)
    (hTerminal : ∀ w ∈ Icc wEnd 0,
      r₁ (t,w) = r₂ (t,pair w) ∧ φ₁ (t,w) = (1-eps) * φ₂ (t,pair w))
    (hInterior : ∀ w ∈ Icc wEnd 0, r₂ (u,pair w) ∈ Icc (a+margin) (b-margin))
    (hStrip : ∀ s ∈ Icc u t, ∀ w ∈ Icc wEnd 0,
      let p₁ := (s,w)
      let p₂ := (s,pair w)
      (∀ i : Fin 3,
        |sourceRadialJet D₁ r₁ (bondiGamma D₁ Ω₁ r₁) i.val p₁ -
          sourceRadialJet S₂ r₂ (bondiGamma S₂ Ω₂ r₂) i.val p₂| ≤
          C * eps * (|s|^(-2-(i.val : ℝ)-eta) + |wEnd|^(1/2 : ℝ)*|s|^(-20 : ℝ))) ∧
      |bondiGammabar D₁ r₁ p₁ - bondiGammabar S₂ r₂ p₂| ≤ C * eps * |s|^(2-eta) ∧
      (∀ j : Fin 2,
        |sourceRadialJet D₁ r₁ (bondiGammabar D₁ r₁) (j.val+1) p₁ -
          sourceRadialJet S₂ r₂ (bondiGammabar S₂ r₂) (j.val+1) p₂| ≤
          C * eps * (|s|^(-(j.val+1 : ℝ)-eta) + |wEnd|^(1/2 : ℝ)*|s|^(-20 : ℝ))) ∧
      (∀ j : Fin 2,
        |sourceRadialJet D₁ r₁ φ₁ (j.val+1) p₁ -
          (1-eps) * sourceRadialJet S₂ r₂ φ₂ (j.val+1) p₂| ≤
          C * eps * (|s|^(-(j.val+1 : ℝ)-eta) + |wEnd|^(1/2 : ℝ)*|s|^(-20 : ℝ))) ∧
      |partialU D₁ φ₁ p₁ - (1-eps)*partialU S₂ φ₂ p₂| ≤ C * eps * |s|^(1-Elem.b0alpha n-eta) ∧
      |sourceRadialJet D₁ r₁ (partialU D₁ φ₁) 1 p₁ -
        (1-eps) * sourceRadialJet S₂ r₂ (partialU S₂ φ₂) 1 p₂| ≤
          C * eps * (|s|^(-2-eta) + |wEnd|^(1/2 : ℝ)*|s|^(-20 : ℝ))) :
    let J := fixedUSlice (bondiMap r₁ '' D₁) u
    let f₁ := fun x => sourceBondiField D₁ r₁ φ₁ (u,x)
    let f₂ := fun x => sourceBondiField D₂ r₂ φ₂ (u,x)
    let K := C * ((2-Elem.b0alpha n-eta)⁻¹ + |u|^(-1-eta) + |u|^(-2-eta) + |u|^(-20 : ℝ))
    ContDiffOn ℝ 3 f₂ (Icc a b) →
    (∀ j : ℕ, j ≤ 3 → ∀ x ∈ Icc a b, |iteratedDerivWithin j f₂ (Icc a b) x| ≤ B) →
    J ⊆ Icc a b ∧ ∀ x ∈ J, ∀ j : ℕ, j ≤ 2 →
      |iteratedDerivWithin j f₁ J x - iteratedDerivWithin j f₂ (Icc a b) x| ≤
        (K + B*(C/2) + B) * eps := by
  intro J f₁ f₂ K hBg hBgJets
  have hn₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have h4n : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  have hEta : eta ≤ 2 := heta.trans ((div_le_iff₀ h4n).2 (by linarith))
  have hWeight : 0 < 2-Elem.b0alpha n-eta := by
    rw [(Elem.b0Par_two_sub_alpha n hn).1]
    apply sub_pos.mpr (heta.trans_lt ?_)
    apply (div_lt_div_iff₀ h4n (by positivity)).2
    nlinarith only [mul_nonneg hn₀.le (show 0 ≤ (n : ℝ)-1 by linarith), hn₀]
  have hJ : J = (fun w => r₁ (u,w)) '' Icc wEnd 0 :=
    (RiiEps.fixed_u_bondi_image u).trans (congrArg _ hSlice₁)
  have huI : u ∈ Icc u t := ⟨le_rfl,hut⟩
  have hRadii (w : ℝ) (hw' : w ∈ Icc wEnd 0) :
      r₁ (u,w) ∈ Icc a b ∧ r₂ (u,pair w) ∈ Icc a b ∧
      |r₁ (u,w) - r₂ (u,pair w)| ≤ C * eps / 2 ∧
      |φ₁ (u,w) - (1-eps) * φ₂ (u,pair w)| ≤ C * eps / (2-Elem.b0alpha n-eta) := by
    obtain ⟨hrT,hφT⟩ := hTerminal w hw'
    obtain ⟨hr,hφ⟩ := strip2_terminalRadiusScalarShifts hut ht hu he.le hC hEta hWeight
      hr₁ hr₂ hφ₁ hφ₂ (hRay₁ w hw') (hRay₂ w hw') hrT hφT
      (fun s hs => (hStrip s hs w hw').2.1)
      (fun s hs => (hStrip s hs w hw').2.2.2.2.1)
    obtain ⟨ha,hb⟩ := hInterior w hw'
    have hm : 0 ≤ margin := (by positivity : 0 ≤ C*eps/2).trans hmargin
    have ⟨hl,hh⟩ := abs_le.mp hr
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hr,hφ⟩
  have hHalf : |wEnd|^(1/2 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hw (by norm_num)
  have hZero : C * eps / (2-Elem.b0alpha n-eta) ≤ K * eps := by
    rw [div_eq_mul_inv, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ he.le
    dsimp [K]
    apply mul_le_mul_of_nonneg_left _ hC
    have h1 := Real.rpow_nonneg (abs_nonneg u) (-1-eta)
    have h2 := Real.rpow_nonneg (abs_nonneg u) (-2-eta)
    have h20 := Real.rpow_nonneg (abs_nonneg u) (-20 : ℝ)
    linarith
  have hOrders (w : ℝ) (hw' : w ∈ Icc wEnd 0) (j : ℕ) (hj : 1 ≤ j) (hj₂ : j ≤ 2) :
      |iteratedDerivWithin j f₁ J (r₁ (u,w)) -
        (1-eps)*iteratedDerivWithin j f₂ (Icc a b) (r₂ (u,pair w))| ≤ K*eps := by
    let i : Fin 2 := ⟨j-1,by omega⟩
    have hi : i.val+1 = j := by dsimp [i]; omega
    have hi' : (i.val : ℝ)+1 = (j : ℝ) := by exact_mod_cast hi
    have h := (hStrip u huI w hw').2.2.2.1 i
    rw [hi,hi'] at h
    have hp : pair w ∈ Icc vEnd 0 := by
      rw [← hSmall]
      exact hRay₂ w hw' huI
    rw [strip2_backgroundJetRestriction hSub hInj₂ hvEnd hab hSmall hSlice₂ hMono hr₂ hBg
      (pair w) hp j (by omega)] at h
    unfold sourceRadialJet at h
    simp only [hSlice₂] at h
    refine h.trans ?_
    have hpow : |u|^(-(j : ℝ)-eta) ≤ |u|^(-1-eta) + |u|^(-2-eta) := by
      rcases (show j = 1 ∨ j = 2 by omega) with hj' | hj'
      · rw [hj', Nat.cast_one]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg u) _)
      · rw [hj', Nat.cast_ofNat]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg u) _)
    have hRem := mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg (abs_nonneg u) (-20 : ℝ))
    rw [one_mul] at hRem
    calc
      _ ≤ C * eps * (|u|^(-1-eta) + |u|^(-2-eta) + |u|^(-20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hpow hRem) (mul_nonneg hC he.le)
      _ ≤ _ := by
        dsimp [K]
        have hExtra : 0 ≤ (2-Elem.b0alpha n-eta)⁻¹ := by positivity
        nlinarith only [mul_nonneg (mul_nonneg hC he.le) hExtra]
  have hIncl : J ⊆ Icc a b := by
    rw [hJ]
    rintro x ⟨w,hw',rfl⟩
    exact (hRadii w hw').1
  refine ⟨hIncl,?_⟩
  intro x hx
  rw [hJ] at hx
  obtain ⟨w,hw',rfl⟩ := hx
  obtain ⟨hA,hD,hR,hF⟩ := hRadii w hw'
  have hPair (j : ℕ) (hj : j ≤ 2) :
      |iteratedDerivWithin j f₁ J (r₁ (u,w)) -
        (1-eps)*iteratedDerivWithin j f₂ (Icc a b) (r₂ (u,pair w))| ≤ K * eps := by
    rcases j with _ | j
    · have h₁ := hInj₁.leftInvOn_invFunOn (hRay₁ w hw' huI)
      have h₂ := hInj₂.leftInvOn_invFunOn (hSub (hRay₂ w hw' huI))
      change Function.invFunOn (bondiMap r₁) D₁ (u,r₁ (u,w)) = (u,w) at h₁
      change Function.invFunOn (bondiMap r₂) D₂ (u,r₂ (u,pair w)) = (u,pair w) at h₂
      simp only [iteratedDerivWithin_zero, f₁, f₂, sourceBondiField, h₁, h₂]
      exact hF.trans hZero
    · exact hOrders w hw' (j+1) (by omega) hj
  exact regionIIEpsilonPart2_commonRadiusC2 hab hA hD hBg hBgJets hB he.le he₁
    (show |r₁ (u,w) - r₂ (u,pair w)| ≤ (C/2)*eps from hR.trans_eq (by ring)) hPair

end CriticalCollapse.RrChainD
