module

public import CriticalCollapse.Proofs.Prio1.RadiusRatioExtension
public import CriticalCollapse.Proofs.Prio1.GammaLeading
public import CriticalCollapse.Proofs.Prio1.Gamma
public import CriticalCollapse.Proofs.RiiOwnerB.C0Assembly

@[expose] public section

namespace CriticalCollapse.Prio1

open Set DoubleNull RiiOwnerB

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): the complete source C0B and
C0X conclusions hold at one coefficient and cutoff before both signs and
all actual source solutions. The outgoing radius extension is obtained from the exact
logarithmic ratio transport with an integrable half-power error; no missing extension is a premise. -/
theorem riiC0BAndC0X (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C0 > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      (∀ p ∈ regionII c Λ uIn,
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
        RiiOwnerA.bootstrapQII n c Λ D (regionIIV n c Λ uIn) Ω2 r φ φa 0 p ≤ 1) →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      ((∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C0⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C0 *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C0 * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C0 * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C0 * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C0 * |p.1| ^ (2 : ℕ)) ∧
      (∃ R_X G₀ V₀ W₀ M₀ : ℝ × ℝ → ℝ,
      ContinuousOn R_X (P ∪ coneC0Minus uIn) ∧ EqOn R_X R P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, |p.1| / 4 ≤ R_X p ∧ R_X p ≤ |p.1| ∧ 0 < R_X p) ∧
      ContinuousOn G₀ (P ∪ coneC0Minus uIn) ∧
      EqOn G₀ (fun p => O p / partialV P R p) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < G₀ p) ∧
      ContinuousOn V₀ (P ∪ coneC0Minus uIn) ∧ EqOn V₀ (partialV P R) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < V₀ p) ∧
      ContinuousOn W₀ (P ∪ coneC0Minus uIn) ∧ EqOn W₀ (fun p => Real.sqrt (O p)) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < W₀ p) ∧
      ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧ EqOn M₀ (partialU P (partialV P R)) P ∧
      ∀ p ∈ P ∪ coneC0Minus uIn,
        (C0⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ G₀ p ∧
          G₀ p ≤ C0 * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ V₀ p ∧
          V₀ p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ W₀ p ^ 2 ∧ W₀ p ^ 2 ≤ C0 * |p.1| ^ (c ^ 2))) := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_sourceBootstrap n hn Λ hΛ A hA
  obtain ⟨UV,hUV,B,hB,HV⟩ := riiDvphiB n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  obtain ⟨UR,hUR,Cr,hCr,HR⟩ := radiusError_source n hn Λ hΛ A hA
  obtain ⟨UL,hUL,Cg,hCg,HL⟩ := gammaLeading_source n hn Λ hΛ
  let q := (2*(n:ℝ)-1)/(2*n)
  let β := 2-q*(q+1)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1-q) (by positivity : 0 < q+2)]
  obtain ⟨US,hUS,HS⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hA (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UV,UG,UR,UL,US] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C0,hC0,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34 hA1 P R O
  have hu (X : ℝ) (hX : X ∈ [1,UC,UV,UG,UR,UL,US]) : uIn ∈ Ico (-X) 0 :=
    ⟨by linarith [huIn.1,HU X hX],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := hu 1 (by simp)
  have HB := HC c hc uIn (hu UC (by simp)) Ω2 r φ hSol hCurve hA34
  have Hφ := HV c hc uIn (hu UV (by simp)) Ω2 r φ hSol hCurve hA34 hA1
  obtain ⟨hRI,hRII,hcurve⟩ := HG c hc uIn (hu UG (by simp)) Ω2 r φ hSol
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  obtain ⟨R₀,U₀,hR₀,eR₀,hU₀,eU₀,hRb⟩ := HB.2
  obtain ⟨Γ₀,hΓ₀,eΓ₀,hΓpos,hΓb⟩ := riiC0X_gamma_of_inputs hn hc hΛ hu1 hC0 hB
    O R (fun p => φ (Eiib299.chartW n p)) hchart HB Hφ
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRID : regionI c Λ uIn ⊆ D := fun p hp =>
    ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcne hΛ hp.2.1)⟩
  have hRIID : regionII c Λ uIn ⊆ D := fun p hp =>
    ⟨hp.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  have hCRI : curveC c Λ uIn ⊆ regionI c Λ uIn := by
    intro p hp
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
    exact ⟨hu.1,hu.2,by rw [hv]; exact (hcurve p.1 hu).le,hv.le⟩
  have hDataD := Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 hRID hCRI hCurve
  have hn1 : 1 ≤ n := by omega
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.2 < 0 :=
    ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro p ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hQD : MapsTo (Eiib299.chartW n) P D := fun p hp => hRIID (hQR hp)
  have hcast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]; push_cast; rfl
  have hpart (p : ℝ × ℝ) (hp : p ∈ P) : partialV P R p =
      (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*partialV D r (Eiib299.chartW n p) := by
    have H := (chart_partials hchart.2.1 hneg hQD
      (hSol.2.2.2.1.differentiableOn (by norm_num)) hp).2
    simpa only [← hcast,Real.rpow_natCast] using H
  have hJ (p : ℝ × ℝ) (hp : p ∈ P) : 0 < 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1) := by
    have hx := abs_pos.mpr (hneg p hp).ne
    positivity
  have hposraw (p : ℝ × ℝ) (hp : p ∈ regionII c Λ uIn) : 0 < partialV D r p := by
    have hpoint : (p.1,coordV n p.2) ∈ P := ⟨p,hp,rfl⟩
    have hd := (HB.1 (p.1,coordV n p.2) hpoint).2.2.1.1
    have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hdpos : 0 < partialV P R (p.1,coordV n p.2) :=
      (by positivity : 0 < C0⁻¹*(|p.1|^(c^2+2)+|coordV n p.2|^(2*(n:ℝ)-1))).trans_le hd
    rw [hpart _ hpoint] at hdpos
    have he : Eiib299.chartW n (p.1,coordV n p.2) = p := by
      exact Prod.ext rfl (SmallB151.negPow_coordV hn1 hp.2.2.2.le)
    rw [he] at hdpos
    exact pos_of_mul_pos_right hdpos (hJ _ hpoint).le
  have eΓraw : EqOn Γ₀ (fun p => Ω2 (Eiib299.chartW n p)/partialV D r (Eiib299.chartW n p)) P := by
    intro p hp
    rw [eΓ₀ hp]
    change O p/partialV P R p = Ω2 (Eiib299.chartW n p)/partialV D r (Eiib299.chartW n p)
    rw [hpart p hp]
    change (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p) /
      ((2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*partialV D r (Eiib299.chartW n p)) = _
    exact mul_div_mul_left _ _ (hJ p hp).ne'
  have hsmall : ∀ u ∈ Ico uIn 0, A*|u|^(2-alphaC c) ≤ 1/4 := by
    intro u hu'
    have hx : 0 < |u| := abs_pos.mpr hu'.2.ne
    have hxS : |u| ≤ US := by rw [abs_of_neg hu'.2]; linarith [hu'.1,huIn.1,HU US (by simp)]
    have H := HS |u| hx hxS
    simpa only [Real.rpow_zero,mul_one,β,alphaC,hc,q] using H
  obtain ⟨V₀,hV₀,eV₀,hVpos⟩ := radiusRatio_extension hn hc hΛ hu1 hA.le hCr.le hCg.le
    hRIID hSol hDataD hposraw (HR c hc uIn (hu UR (by simp)) Ω2 r φ hSol hCurve hA34)
    (fun p hp => HL c hc uIn (hu UL (by simp)) (fun p => Ω2 p/partialV D r p) p hp (hA34 p hp).1)
    hsmall hR₀ hΓ₀ eR₀ eΓraw
  let Q := P ∪ coneC0Minus uIn
  let O₀ : ℝ × ℝ → ℝ := fun p => Γ₀ p*V₀ p
  have hO₀ : ContinuousOn O₀ Q := hΓ₀.mul hV₀
  have eO₀ : EqOn O₀ O P := by
    intro p hp
    dsimp only [O₀]
    rw [eΓ₀ hp,eV₀ hp]
    exact div_mul_cancel₀ _ (by
      have hx : 0 < |p.1| := abs_pos.mpr ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1.ne
      exact ((by positivity : 0 < C0⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1))).trans_le (HB.1 p hp).2.2.1.1).ne')
  have hOpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < O₀ p := mul_pos (hΓpos p hp) (hVpos p hp)
  let W₀ : ℝ × ℝ → ℝ := fun p => Real.sqrt (O₀ p)
  let M₀ : ℝ × ℝ → ℝ := fun p => (Λ/2)*O₀ p*R₀ p
  have hW₀ : ContinuousOn W₀ Q := hO₀.sqrt
  have eW₀ : EqOn W₀ (fun p => Real.sqrt (O p)) P := by
    intro p hp
    dsimp only [W₀]
    rw [eO₀ hp]
  have hWpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < W₀ p := Real.sqrt_pos.mpr (hOpos p hp)
  have hM₀ : ContinuousOn M₀ Q := (hO₀.const_mul (Λ/2)).mul hR₀
  have eM₀ : EqOn M₀ (partialU P (partialV P R)) P := by
    intro p hp
    dsimp only [M₀]
    rw [eO₀ hp,eR₀ hp]
    have H := (hchart.2.2.2.2.2.2 p hp).2.1
    linarith
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hXQ (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := by
    rcases hp with hp | hp
    · exact abs_pos.mpr ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1.ne
    · exact abs_pos.mpr hp.2.1.ne
  have hxC : ContinuousOn (fun p : ℝ × ℝ => |p.1|) Q := continuous_fst.abs.continuousOn
  have hxP (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^a) Q :=
    hxC.rpow_const (fun p hp => Or.inl (hXQ p hp).ne')
  have hyC : ContinuousOn (fun p : ℝ × ℝ => |p.2|^(2*(n:ℝ)-1)) Q :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 2*(n:ℝ)-1)).comp continuous_snd.abs).continuousOn
  have hvWeight := (hxP (c^2+2)).add hyC
  have hvl := regionII_boundary_le hn hc hΛ (hvWeight.const_mul C0⁻¹) hV₀ (by
    intro p hp; rw [eV₀ hp]; exact (HB.1 p hp).2.2.1.1)
  have hvh := regionII_boundary_le hn hc hΛ hV₀ (hvWeight.const_mul C0) (by
    intro p hp; rw [eV₀ hp]; exact (HB.1 p hp).2.2.1.2)
  have hol := regionII_boundary_le hn hc hΛ ((hxP (c^2)).const_mul C0⁻¹) hO₀ (by
    intro p hp; rw [eO₀ hp]; exact (HB.1 p hp).2.2.2.1.1)
  have hoh := regionII_boundary_le hn hc hΛ hO₀ ((hxP (c^2)).const_mul C0) (by
    intro p hp; rw [eO₀ hp]; exact (HB.1 p hp).2.2.2.1.2)
  refine ⟨HB,R₀,Γ₀,V₀,W₀,M₀,hR₀,eR₀,?_,hΓ₀,eΓ₀,hΓpos,hV₀,eV₀,hVpos,
    hW₀,eW₀,hWpos,hM₀,eM₀,?_⟩
  · intro p hp
    exact ⟨(hRb p hp).1,(hRb p hp).2.1,(hRb p hp).2.2.1⟩
  · intro p hp
    refine ⟨hΓb p hp,⟨hvl p hp,hvh p hp⟩,?_⟩
    change C0⁻¹*|p.1|^(c^2) ≤ Real.sqrt (O₀ p)^2 ∧ Real.sqrt (O₀ p)^2 ≤ C0*|p.1|^(c^2)
    rw [Real.sq_sqrt (hOpos p hp).le]
    exact ⟨hol p hp,hoh p hp⟩


end CriticalCollapse.Prio1
