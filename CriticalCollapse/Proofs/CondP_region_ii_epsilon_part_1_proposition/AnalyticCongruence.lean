module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AnalyticRows
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenEnergyReadings

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData EpsChainB
set_option autoImplicit false

private theorem nativeEnergy_congr {n : ℕ} (hn : 4 ≤ n) {Λ a ε : ℝ}
    (hΛ : Λ < 0) (he : ε ∈ Ioo 0 1) {Φ f g : ℝ × ℝ → ℝ}
    (eq : EqOn f g (firstStripV n (b0c n) Λ a ε)) {z : ℝ × ℝ}
    (hz : z ∈ firstStripV n (b0c n) Λ a ε) :
    differenceEnergyV n (b0c n) Λ a ε Φ f z = differenceEnergyV n (b0c n) Λ a ε Φ g z ∧
    differenceEnergyU n (b0c n) Λ a ε Φ f z = differenceEnergyU n (b0c n) Λ a ε Φ g z := by
  let T := firstStripV n (b0c n) Λ a ε
  have scaled : EqOn (fun q => (1-ε)*f q) (fun q => (1-ε)*g q) T := fun _ hp => congrArg ((1-ε)*·) (eq hp)
  let P := differenceV T n ε Φ (fun q => (1-ε)*g q)
  let Q := differenceU T Φ (fun q => (1-ε)*g q)
  have H := firstStrip_frozenEnergyReadings hn hΛ he.1 he.2 (Φ := Φ) (φ := f) (F := P) (G := Q) hz
    (fun q hq => by unfold P differenceV; rw [Calc.partialV_congr scaled hq])
    (fun q hq => by unfold Q differenceU; rw [Calc.partialU_congr scaled hq])
  have J := firstStrip_frozenEnergyReadings hn hΛ he.1 he.2 (Φ := Φ) (φ := g) (F := P) (G := Q) hz
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨H.1.trans J.1.symm,H.2.trans J.2.symm⟩

private theorem nativeRadial_congr {D : Set (ℝ × ℝ)} {r r' f f' : ℝ × ℝ → ℝ}
    (hr : EqOn r r' D) (hf : EqOn f f' D) (i : ℕ) :
    EqOn (((BdBondi.radial D r)^[i]) f) (((BdBondi.radial D r')^[i]) f') D := by
  induction i with
  | zero => exact hf
  | succ j ih =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    exact congrArg₂ (· / ·) (Calc.partialV_congr ih hp) (Calc.partialV_congr hr hp)

/-- Within-domain equality of the supplied and normalized background fields
preserves all estimates, including the two closed-triangle integrals. -/
theorem firstStrip_analyticRows_congr {n : ℕ} (hn : 4 ≤ n) {Λ a ε η C : ℝ} (hΛ : Λ < 0)
    (he : ε ∈ Ioo 0 1) {D DB : Set (ℝ × ℝ)} {O r f Ω₁ r₁ f₁ R₁ F₁ Ω₂ r₂ f₂ R₂ F₂ : ℝ × ℝ → ℝ}
    (hsub : RrChainC.firstStrip (b0c n) Λ a ε ⊆ DB)
    (eO : EqOn Ω₁ Ω₂ DB) (er : EqOn r₁ r₂ DB) (ef : EqOn f₁ f₂ DB)
    (eR : EqOn R₁ R₂ (firstStripV n (b0c n) Λ a ε)) (eF : EqOn F₁ F₂ (firstStripV n (b0c n) Λ a ε))
    (H : firstStripAnalyticRows n (b0c n) Λ a ε η C D DB O r f Ω₁ r₁ f₁ R₁ F₁) :
    firstStripAnalyticRows n (b0c n) Λ a ε η C D DB O r f Ω₂ r₂ f₂ R₂ F₂ := by
  let c := b0c n
  let T := firstStripV n c Λ a ε
  let S := RrChainC.firstStrip c Λ a ε
  let inv := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
  have eg : EqOn (Model2.renormLapse DB Ω₁ r₁) (Model2.renormLapse DB Ω₂ r₂) DB :=
    fun _ hp => congrArg₂ (· / ·) (eO hp) (Calc.partialV_congr er hp)
  have egB : EqOn (Gt36.bondiGamma DB Ω₁ r₁) (Gt36.bondiGamma DB Ω₂ r₂) DB := eg
  have ebar : EqOn (Gt36.bondiGammabar DB r₁) (Gt36.bondiGammabar DB r₂) DB := fun _ hp =>
    congrArg ((-2:ℝ)*·) (Calc.partialU_congr er hp)
  have eN : EqOn (partialU DB f₁) (partialU DB f₂) DB := fun _ hp => Calc.partialU_congr ef hp
  have eRᵤ : EqOn (partialU T R₁) (partialU T R₂) T := fun _ hp => Calc.partialU_congr eR hp
  have esc : EqOn (fun z => (1-ε)*F₁ z) (fun z => (1-ε)*F₂ z) T := fun _ hz => congrArg ((1-ε)*·) (eF hz)
  have hneg : Rrx294.epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε _ hΛ
    (mul_pos (sub_pos.mpr he.2) (b0Par_c_pos n hn)).ne' (uEps_neg he.1)
  have eChart : EqOn (Model2.renormLapse DB Ω₁ r₁ ∘ inv) (Model2.renormLapse DB Ω₂ r₂ ∘ inv) T := by
    rintro _ ⟨p,hp,rfl⟩
    have eq : inv (toUV n p) = p := Prod.ext rfl (b0vOfV_b0Vchart hn (hp.2.trans_lt hneg))
    change Model2.renormLapse DB Ω₁ r₁ (inv (toUV n p)) = _
    rw [eq]
    simpa only [Function.comp_apply,eq] using eg (hsub hp)
  have ueq {g x y : ℝ × ℝ → ℝ} (e : EqOn x y T) {z} (hz : z ∈ T) :
      differenceU T g x z = differenceU T g y z := congrArg (_ - ·) (Calc.partialU_congr e hz)
  have veq {g x y : ℝ × ℝ → ℝ} (e : EqOn x y T) {z} (hz : z ∈ T) :
      differenceV T n ε g x z = differenceV T n ε g y z := congrArg (_ - ·) (Calc.partialV_congr e hz)
  have transport {x y w : ℝ} (eq : x = y) (h : |x| ≤ w) : |y| ≤ w := (congrArg abs eq).ge.trans h
  obtain ⟨en,fr,bo⟩ := H
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hz : toUV n p ∈ T := ⟨p,hp,rfl⟩
    have energy := nativeEnergy_congr hn hΛ he (Φ := f ∘ inv) eF hz
    have row := en p hp
    dsimp only at row ⊢
    refine ⟨energy.1.ge.trans row.1,energy.2.ge.trans row.2.1,?_,transport (veq eR hz) row.2.2.2⟩
    exact transport (congrArg (fun x : ℝ => (Model2.renormLapse D O r p)⁻¹ - x⁻¹) (eg (hsub hp))) row.2.2.1
  · intro z hz
    obtain ⟨r₀,u₀,m₀,f₀,v₀,g₀⟩ := fr z hz
    exact ⟨transport (congrArg ((r ∘ inv) z - ·) (eR hz)) r₀,
      transport (ueq eR hz) u₀,transport (veq eRᵤ hz) m₀,
      transport (ueq esc hz) f₀,transport (veq esc hz) v₀,transport (veq eChart hz) g₀⟩
  · dsimp only
    intro p hp
    have hq := hsub hp
    obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bo p hp
    refine ⟨fun i hi => ?_,?_,fun j h₁ h₂ => ?_,fun j h₁ h₂ => ?_,?_,?_⟩
    · simpa only [← nativeRadial_congr er egB i hq] using b₁ i hi
    · simpa only [← ebar hq] using b₂
    · simpa only [← nativeRadial_congr er ebar j hq] using b₃ j h₁ h₂
    · simpa only [← nativeRadial_congr er ef j hq] using b₄ j h₁ h₂
    · simpa only [← eN hq] using b₅
    · exact transport (congrArg (fun x : ℝ => BdBondi.radial D r (partialU D f) p - (1-ε)*x) (nativeRadial_congr er eN 1 hq)) b₆

end CriticalCollapse.Cond
