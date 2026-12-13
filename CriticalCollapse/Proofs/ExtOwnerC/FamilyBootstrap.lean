module

public import CriticalCollapse.Proofs.ExtOwnerC.CharacteristicCarrier
public import CriticalCollapse.Proofs.ExtOwnerC.EnergyLocality
public import CriticalCollapse.Proofs.ExtOwnerA.Complete
public import CriticalCollapse.Proofs.Fb241.Locality

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Source bootstrap closure (main-2026-12-04.tex L2126), actual-family
instantiation for P51E3-BASE: apply the complete proved auxiliary closure
export to the retained full-rectangle family. Characteristic carriers,
maximality, normal/mixed jet restrictions, both energy integrals and
forcing locality are all proved internally. The endpoint coefficient
precedes both exponents; thresholds precede every field and epsilon. -/
theorem exteriorAuxiliaryFamily_bootstrapClosure
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ δ₁ δ₂ : ℝ,
    1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a ε T : ℝ, 0 < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)
    D ⊆ D ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε) ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1)) := by
  let H := C_H*(1+κ/2)
  have hCH0 : 0 < C_H := by linarith
  have hH : C_H ≤ H := by dsimp [H]; nlinarith only [hCH0,hκ]
  have hHκ : C_H*(κ/2) ≤ H := by dsimp [H]; nlinarith only [hCH0]
  obtain ⟨Cw,hCw,hclosure⟩ := ExtOwnerA.mainPropositionAuxiliaryExteriorRegion_bootstrapClosure
    n k hn hk Λ κ H hΛ hκ (hCH.trans hH)
  refine ⟨Cw,hCw,?_⟩
  intro δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  obtain ⟨U,Vstar,hU,hU1,hV,hV1,hclosed⟩ := hclosure δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  refine ⟨U,Vstar,hU,hU1,hV,hV1,?_⟩
  intro a ε T hε hεin haU hT hTV B F
  dsimp only
  have ha : a < -ε := by linarith
  obtain ⟨S,hS,hsub,_⟩ := exteriorFamily_positive_background_collar B F hε hεin hT.le
  obtain ⟨b,hbΩ,hbr,hbφ⟩ := exteriorBackground_characteristicData B hε hεin hS hsub hCH0 hH hHκ
  obtain ⟨y,hy,hy0,hy1,m,hD,hΩ,hr,hφ⟩ := exteriorAuxiliaryFamily_development B F hε hεin hT hS hsub
  have hmax : LocRi191.IsMaximalBackwardDevelopment m := by
    intro e hme _ _ _
    apply subset_antisymm
    · rw [hD]
      exact e.sub
    · exact hme
  have hc := hclosed a ε T S hε hεin haU hT hTV hS b
  rw [hbΩ,hbr,hbφ] at hc
  have hbounds := hc y hy hy0 hy1 m hmax
  rw [hD,hΩ,hr,hφ] at hbounds
  let Q := Icc a (-ε) ×ˢ Icc (-S) 0
  let D := exteriorAux a ε T
  let w := Elem.b0c n^2+1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc (by linarith))
  have hnrm (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f B.domain) (hj : j ≤ N)
      (u : ℝ) (hu : u ∈ Icc a (-ε)) :
      ((partialV Q)^[j] f) (u,0) = ((partialV B.domain)^[j] f) (u,0) :=
    normal_subset hsub hQ B.solution.2.1 j (hf.of_le (by exact_mod_cast hj))
      ⟨hu,by constructor <;> linarith⟩
  have hlog := B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')
  have hpsi : EqOn (Ren227.renormalizedScalarField k Q B.scalar (F.scalar ε))
      (Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)) D := by
    intro p hp
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hnrm k j B.scalar B.solution.2.2.2.2.1 (by have := Finset.mem_range.mp hj; omega) p.1 hp.1]
  refine ⟨Subset.rfl,?_,?_⟩
  · intro u hu V hV i hi
    have hh := hbounds.2.1 u hu V hV i (by omega)
    rw [hnrm (k+1) (i+1) B.radius B.solution.2.2.2.1 (by omega) u hu,
      hnrm k i _ hlog (by omega) u hu] at hh
    have hflux := exteriorFluxU_congr_rectangle hpsi hu hV i
    have henergy := exteriorEnergyV_congr_rectangle hpsi hu hV i
    dsimp only [Q,D,exteriorAux] at hflux henergy hh
    rw [hflux,henergy] at hh
    exact hh
  · intro u hu V hV i hi
    have hh := hbounds.2.2 u hu V hV i (by omega)
    rw [hnrm (k+1) (i+1) B.radius B.solution.2.2.2.1 (by omega) u hu,
      hnrm k i _ hlog (by omega) u hu] at hh
    have hflux := exteriorFluxU_congr_rectangle hpsi hu hV i
    have henergy := exteriorEnergyV_congr_rectangle hpsi hu hV i
    dsimp only [Q,D,exteriorAux] at hflux henergy hh
    rw [hflux,henergy] at hh
    have hp : (u,V) ∈ D := ⟨hu,hV⟩
    have hslice : {v | (v,V) ∈ D} = Icc a (-ε) := by
      ext v
      simp only [D,exteriorAux,mem_ofPred_eq,mem_prod,and_iff_left hV]
    have hf := Fb241.p52gFb_residual_congr (r := F.radius ε) hpsi i hp
    dsimp only [Q,D,exteriorAux] at hf hslice
    rw [hf,hslice] at hh
    exact hh

end CriticalCollapse.ExtOwnerC
