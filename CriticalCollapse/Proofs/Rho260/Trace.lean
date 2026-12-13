module

public import CriticalCollapse.Proofs.Rho254.Model

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Core239 CentreExt GtCt14 Loc4 GAb1 C3Gauge DoubleNull SmallSet2.Unique

/-- Graph node GT-CT-MAIN#rho-extension: restriction to a
positive initial subinterval preserves the pinned centre ball with its exact sum norm. -/
theorem traceBall_restrict {β a b K c : ℝ} {F : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hF : F ∈ traceBall β b K c) :
    F ∈ traceBall β a K c := by
  have hd (j : ℕ) (hj : j ≤ 2) (x : ℝ) (hx : x ∈ Icc 0 a) :=
    iteratedDerivWithin_Icc_restrict ha hab hF.1.1 hj hx
  have hsub : holderSet β a (iteratedDerivWithin 2 F (Icc 0 a)) ⊆
      holderSet β b (iteratedDerivWithin 2 F (Icc 0 b)) := by
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨x, ⟨hx.1, hx.2.trans hab⟩, y, ⟨hy.1, hy.2.trans hab⟩, hxy, ?_⟩
    rw [hd 2 le_rfl x hx, hd 2 le_rfl y hy]
  have hck : ckNorm 2 a F ≤ ckNorm 2 b F := by
    apply ckNorm_le ckNorm_nonneg
    intro j hj x hx
    rw [hd j hj x hx]
    exact abs_le_ckNorm hF.1.1 hj ⟨hx.1, hx.2.trans hab⟩
  have hh : holderSemi β a (iteratedDerivWithin 2 F (Icc 0 a)) ≤
      holderSemi β b (iteratedDerivWithin 2 F (Icc 0 b)) := by
    apply Real.sSup_le
    · intro q hq
      exact le_csSup hF.1.2 (hsub hq)
    · apply Real.sSup_nonneg
      rintro q ⟨x, -, y, -, -, rfl⟩
      positivity
  exact ⟨⟨hF.1.1.mono (Icc_subset_Icc le_rfl hab), hF.1.2.mono hsub⟩,
    hF.2.1, (add_le_add hck hh).trans hF.2.2⟩

/-- Graph node GT-CT-MAIN#rho-extension: in the model
image of the core solution the restricted centre gauge is the inverse of h; its trace
is exactly F on [0,g(V)] and has the same C^{2,beta} bound. -/
theorem modelCentreTrace_restrict {Λ β δ K c V : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hF : F ∈ traceBall β δ K c) (hX : X ∈ classUJ Λ F 0 δ)
    (hV : 0 < V)
    (hdif : IsIncrDiffeoOn 3 (fun s => 2 * toNullField X.1 (0,s))
      (Function.invFunOn (fun s => 2 * toNullField X.1 (0,s)) (Icc 0 δ))
      (Icc 0 δ) ((fun s => 2 * toNullField X.1 (0,s)) '' Icc 0 δ))
    (hh0 : 2 * toNullField X.1 (0,0) = 0)
    (hVend : V ≤ 2 * toNullField X.1 (0,δ)) :
    let h := fun s => 2 * toNullField X.1 (0,s)
    let g := Function.invFunOn h (Icc 0 δ)
    let φm := fun p : ℝ × ℝ => toNullField X.2.2 (g p.1,g p.2)
    0 < g V ∧ g V ≤ δ ∧ F ∈ traceBall β (g V) K c ∧
      (∀ s ∈ Icc 0 (g V), φm (h s,h s) = F s) := by
  dsimp only
  let h := fun s => 2 * toNullField X.1 (0,s)
  let g := Function.invFunOn h (Icc 0 δ)
  change IsIncrDiffeoOn 3 h g (Icc 0 δ) (h '' Icc 0 δ) at hdif
  have h0 : h 0 = 0 := hh0
  have him : h '' Icc 0 δ = Icc 0 (h δ) := by
    simpa only [h0] using
      hdif.contDiffOn.continuousOn.image_Icc_of_monotoneOn hδ.le hdif.strictMonoOn.monotoneOn
  have hVm : V ∈ h '' Icc 0 δ := by rw [him]; exact ⟨hV.le,hVend⟩
  have hgV : g V ∈ Icc 0 δ := hdif.mapsTo_inv hVm
  have hright : h (g V) = V := hdif.rightInvOn hVm
  have hgV0 : 0 < g V := by
    by_contra hn
    have he : g V = 0 := le_antisymm (le_of_not_gt hn) hgV.1
    rw [he,h0] at hright
    linarith
  refine ⟨hgV0,hgV.2,traceBall_restrict hgV0 hgV.2 hF,?_⟩
  intro s hs
  have hsδ : s ∈ Icc 0 δ := ⟨hs.1,hs.2.trans hgV.2⟩
  change toNullField X.2.2 (g (h s),g (h s)) = F s
  rw [hdif.leftInvOn hsδ]
  have hc := hX.2.2.2.2.2.2.2 (0,s)
    ⟨⟨le_rfl,by linarith,by simpa using hs.1,by simpa using hsδ.2⟩,rfl⟩
  simpa [toNullField,Function.comp,rhoTMap] using hc.2.2.2.2.1

end CriticalCollapse.Rho260
