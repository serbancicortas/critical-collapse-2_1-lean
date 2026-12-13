module

public import CriticalCollapse.Proofs.Rho260.C3Main

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Core239 Rho254 GtCt14 Loc4 ReadyD179 GtCore148 Abel
open CentreExt SmallSet2.Unique DoubleNull C3Gauge
open C3xCont212 ZClass Loc4b Flat Loc4Tame157
open _root_.CriticalCollapse.Inv

/-- Graph node C3-CT-MAIN#rho-extension (280–348):
the linear operator with its exact Ck/Y/Y3 bounds, the extended datum bounds
and cap, and the domain and fixed-point reach/restriction clauses, directly.
The field clauses retain the standing Lambda<0 setting of. -/
theorem c3CtMainRhoExtension_of_negativeLambda (Λ α : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (M : ℝ) :
    (∀ m : ℕ, m ≤ 3 → (∑ j, ext3C j*(-ext3Lam j)^m) = 1) ∧
    (ext3A 0 = 4929 ∧ ext3A 1 = 1311 ∧ ext3A 2 = 369 ∧ ext3A 3 = 111) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/2 →
      (∀ a b : ℝ, ∀ f g : ℝ → ℝ,
        ext3 ρ (fun x => a*f x+b*g x) = fun x => a*ext3 ρ f x+b*ext3 ρ g x) ∧
      (∀ f : ℝ → ℝ, EqOn (ext3 ρ f) f (Icc 0 ρ)) ∧
      (∀ k : ℕ, k ≤ 3 → ∀ f : ℝ → ℝ, ContDiffOn ℝ k f (Icc 0 ρ) →
        ContDiffOn ℝ k (ext3 ρ f) (Icc 0 (2*ρ)) ∧
        ckNorm k (2*ρ) (ext3 ρ f) ≤ 4929*ckNorm k ρ f ∧
        ∀ m ≤ k, EqOn (iteratedDerivWithin m (ext3 ρ f) (Icc 0 (2*ρ)))
          (reflExt ρ (ext3D m) (iteratedDerivWithin m f (Icc 0 ρ))) (Icc 0 (2*ρ))) ∧
      (∀ f : ℝ → ℝ, MemY α ρ f → MemY α (2*ρ) (ext3 ρ f) ∧
        ySemi α (2*ρ) (ext3 ρ f) ≤ (2:ℝ)^(2-α)*369*ySemi α ρ f ∧
        yNorm α (2*ρ) (ext3 ρ f) ≤ 4929*yNorm α ρ f) ∧
      (∀ f : ℝ → ℝ, MemY3 α ρ f → MemY3 α (2*ρ) (ext3 ρ f) ∧
        y3Semi α (2*ρ) (ext3 ρ f) ≤ (2:ℝ)^(2-α)*111*y3Semi α ρ f ∧
        y3Norm α (2*ρ) (ext3 ρ f) ≤ 4929*y3Norm α ρ f)) ∧
    (∀ (M3 ρ : ℝ) (φ : ℝ → ℝ), 0 < ρ → MemY3 α ρ φ → yNorm α ρ φ ≤ M → y3Norm α ρ φ ≤ M3 →
      let ψ := ext3 (rhoHat ρ) φ
      let L := 2*rhoHat ρ
      0 < L ∧ L ≤ 1 ∧ MemY α L ψ ∧ MemY3 α L ψ ∧
        yNorm α L ψ ≤ cE*M ∧ y3Norm α L ψ ≤ cE*M3 ∧ ckNorm 1 L ψ ≤ cE*M ∧
        ψ 0 = φ 0 ∧ EqOn ψ φ (Icc 0 (rhoHat ρ)) ∧
        (∀ δ, δ ≤ 64/17*rhoHat ρ → 17/32*δ ≤ L)) ∧
    (∀ {ρ δ : ℝ} {φ F : ℝ → ℝ} {X : Triple},
      0 < ρ → MemY3 α ρ φ → yNorm α ρ φ ≤ M → 0 < δ → δ ≤ rhoC3Delta Λ α M ρ →
      F ∈ traceBall (α-1/2) δ (Inv216.ballRadius α (cE*M)) (φ 0) →
      X ∈ classUJ Λ F 0 δ → centreConeRadius X '' Icc 0 δ ⊆ Icc 0 (2*rhoHat ρ)) ∧
    (∀ {ρ : ℝ} {φ F : ℝ → ℝ} {X : Triple},
    ∀ (_hρ : 0 < ρ)
    (_hφ : MemY3 α ρ φ) (_hφM : yNorm α ρ φ ≤ M)
    (_hF : F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ)
      (Inv216.ballRadius α (cE*M)) (φ 0))
    (_hF3 : ContDiffOn ℝ 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))
    (_hH3 : BddAbove (holderSet (α-1/2) (rhoC3Delta Λ α M ρ)
      (iteratedDerivWithin 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))))
    (_hX : X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ))
    (_hfix : EqOn F (abelInverse (rhoC3Delta Λ α M ρ) (fun v =>
      ext3 (rhoHat ρ) φ (centreConeRadius X v)-centreCorrection (rhoC3Delta Λ α M ρ) X v))
      (Icc 0 (rhoC3Delta Λ α M ρ))),

    let δ := rhoC3Delta Λ α M ρ
    let K := Inv216.ballRadius α (cE*M)
    let h := fun s => 2*toNullField X.1 (0,s)
    let g := Function.invFunOn h (Icc 0 δ)
    let rm := fun p : ℝ × ℝ => toNullField X.1 (g p.1,g p.2)
    let φm := fun p : ℝ × ℝ => toNullField X.2.2 (g p.1,g p.2)
    let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (g p.1,g p.2)) /
      (derivWithin h (Icc 0 δ) (g p.1)*derivWithin h (Icc 0 δ) (g p.2))
    0 < rhoC3V0 Λ α M ∧ 0 < rhoC3VStar Λ α M ρ ∧
    rhoC3VStar Λ α M ρ ≤ 2*ρ ∧ K = 9*cE*Inv216.cA2 α*M+1 ∧
    rhoC3VStar Λ α M ρ ≤ h δ ∧
    ContDiffOn ℝ 4 h (Icc 0 δ) ∧
    IsDevelopment 3 Λ (rhoC3VStar Λ α M ρ/2) φ
      (centreTriangle 0 (rhoC3VStar Λ α M ρ)) Ωm rm φm ∧
    (∀ Ω' r' φ', IsDevelopment 2 Λ (rhoC3VStar Λ α M ρ/2) φ
      (centreTriangle 0 (rhoC3VStar Λ α M ρ)) Ω' r' φ' →
      EqOn (GtMisc.fieldTuple Ωm rm φm) (GtMisc.fieldTuple Ω' r' φ')
        (centreTriangle 0 (rhoC3VStar Λ α M ρ))) ∧
    0 < g (rhoC3VStar Λ α M ρ) ∧ g (rhoC3VStar Λ α M ρ) ≤ δ ∧
    F ∈ traceBall (α-1/2) (g (rhoC3VStar Λ α M ρ)) K (φ 0) ∧
    (∀ s ∈ Icc 0 (g (rhoC3VStar Λ α M ρ)), φm (h s,h s) = F s) ∧
    EqOn (fun p : ℝ × ℝ => φm (h (p.2-p.1),h (p.2+p.1))) X.2.2
      (deltaJ 0 (g (rhoC3VStar Λ α M ρ))) ∧
    (let a := g (rhoC3VStar Λ α M ρ)
    kappa2 0 a F ≤ K ∧
    etaJ 0 a α 2 F ≤ K ∧
      -- (a)
      ContDiffOn ℝ 4 X.1 (deltaJ 0 a) ∧
      ContDiffOn ℝ 3 X.2.1 (deltaJ 0 a) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ 0 a) ∧
      -- (b)
      zThree α (deltaJ 0 a) X < ⊤ ∧
      topTripleNorm 3 (deltaJ 0 a) X + (zThree α (deltaJ 0 a) X).toReal ≤
        tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
          (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      x3AlphaNorm α 0 a X.2.2 ≤
        bigL2 Λ (kappa2 0 a F) +
          tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
            (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      fieldCombinedSemi 4 (α-1/2) α (deltaJ 0 a) X.1 +
          fieldCombinedSemi 3 (α-1/2) α (deltaJ 0 a) X.2.1 ≤
        tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
          (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      -- (c)
      ContDiffOn ℝ 3 (sideS (SmallSet2.Unique.scalarSource 0 a X)) (deltaJ 0 a) ∧
      zTop 3 α (deltaJ 0 a) (sideS (SmallSet2.Unique.scalarSource 0 a X)) < ⊤ ∧
      x3AlphaNorm α 0 a (sideS (SmallSet2.Unique.scalarSource 0 a X)) ≤
        cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^(1-(α-1/2)) ∧
      cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^(1-(α-1/2)) ≤
        cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^((1-α)/2) ∧
      -- Z₂
      zTwo α (deltaJ 0 a) X ≤
        ENNReal.ofReal (z2Star Λ α (kappa2 0 a F) (etaJ 0 a α 2 F))) ) := by
  refine ⟨fun m hm => ext3D_sum hm,ext3A_values,?_,?_,?_,?_⟩
  · intro ρ hρ _
    refine ⟨fun a b f g => ext3_linear ρ a b f g,
      fun f x hx => reflExt_of_le hx.2,?_,?_,?_⟩
    · intro k hk f hf
      exact ⟨(ext3_Ck_and_jets hρ hk hf).1,ext3_ckNorm hρ hk hf,
        (ext3_Ck_and_jets hρ hk hf).2⟩
    · intro f hf
      exact ext3_memY hρ hα hf
    · intro f hf
      exact ext3_memY3 hρ hα hf
  · intro M3 ρ φ hρ hφ hM hM3
    exact c3CtMainRhoExtension_data hα hρ hφ hM hM3
  · intro ρ δ φ F X hρ hφ hM hδ hw hF hX
    exact c3CtMainRhoExtension_domain hΛ hα hρ hφ hM hδ hw hF hX
  · intro ρ φ F X hρ hφ hM hF hF3 hH3 hX hfix
    exact c3CtMainRhoExtension_fixedPoint hΛ hα hρ hφ hM hF hF3 hH3 hX hfix

end CriticalCollapse.Rho260
