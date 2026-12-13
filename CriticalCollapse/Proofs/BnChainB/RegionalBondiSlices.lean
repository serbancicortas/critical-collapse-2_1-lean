module

public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.EpsChainB.IncomingConvergence

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph nodes BN-05e and BN-05d (BNASM-CLOSE §5 and its review §4).
Identify a native Bondi cone slice with the corresponding radial interval
in the common chart. The chart map need only map the native slice into the
whole cone and preserve its scalar and radius. The one-sided radial jets
agree through the full available order, including at both seam endpoints. -/
theorem bn05_regional_bondi_jets {m : ℕ} {u a b l h : ℝ}
    {D : Set (ℝ × ℝ)} {rNative φNative r φ : ℝ × ℝ → ℝ}
    {chart : ℝ → ℝ}
    (hab : a < b) (hlh : l < h)
    (hNative : BondiConv2.fixedUSlice D u = Icc l h)
    (hLocalMono : StrictMonoOn (fun x => rNative (u,x)) (Icc l h))
    (hLocalCont : ContinuousOn (fun x => rNative (u,x)) (Icc l h))
    (hMono : StrictMonoOn (fun x => r (u,x)) (Icc a b))
    (hChart : MapsTo chart (Icc l h) (Icc a b))
    (hFields : ∀ x ∈ Icc l h, rNative (u,x) = r (u,chart x) ∧
      φNative (u,x) = φ (u,chart x))
    (hReg : ContDiffOn ℝ m (coneDatum u a b r φ) (Icc (r (u,a)) (r (u,b)))) :
    let J := BondiConv2.fixedUSlice (Gt36.bondiMap rNative '' D) u
    J = Icc (rNative (u,l)) (rNative (u,h)) ∧
    J ⊆ Icc (r (u,a)) (r (u,b)) ∧
    ∀ j : ℕ, j ≤ m → ∀ ρ ∈ J,
      iteratedDerivWithin j (EpsChainB.incomingBondiScalar D rNative φNative u) J ρ =
        iteratedDerivWithin j (coneDatum u a b r φ) (Icc (r (u,a)) (r (u,b))) ρ := by
  let J := BondiConv2.fixedUSlice (Gt36.bondiMap rNative '' D) u
  have hImage : J = (fun x => rNative (u,x)) '' Icc l h := by
    ext ρ
    constructor
    · rintro ⟨⟨v,x⟩, hp, he⟩
      change (v,rNative (v,x)) = (u,ρ) at he
      have hv : v = u := congrArg Prod.fst he
      subst v
      exact ⟨x, hNative ▸ hp, congrArg Prod.snd he⟩
    · rintro ⟨x,hx,rfl⟩
      have hxNative : x ∈ BondiConv2.fixedUSlice D u := hNative.symm ▸ hx
      exact ⟨(u,x), hxNative, rfl⟩
  have hJIcc : J = Icc (rNative (u,l)) (rNative (u,h)) :=
    hImage.trans (hLocalCont.image_Icc_of_monotoneOn hlh.le hLocalMono.monotoneOn)
  have hSub : J ⊆ Icc (r (u,a)) (r (u,b)) := by
    rw [hImage]
    rintro ρ ⟨x,hx,rfl⟩
    change rNative (u,x) ∈ _
    rw [(hFields x hx).1]
    exact ⟨hMono.monotoneOn ⟨le_rfl,hab.le⟩ (hChart hx) (hChart hx).1,
      hMono.monotoneOn (hChart hx) ⟨hab.le,le_rfl⟩ (hChart hx).2⟩
  have hEq : EqOn (EpsChainB.incomingBondiScalar D rNative φNative u)
      (coneDatum u a b r φ) J := by
    intro ρ hρ
    have hPre : ∃ p ∈ D, Gt36.bondiMap rNative p = (u,ρ) := hρ
    let p := invFunOn (Gt36.bondiMap rNative) D (u,ρ)
    have hp : p ∈ D := invFunOn_mem hPre
    have he : (p.1,rNative p) = (u,ρ) := invFunOn_eq hPre
    have hv : p.1 = u := congrArg Prod.fst he
    have hPair : p = (u,p.2) := Prod.ext hv rfl
    have hxNative : p.2 ∈ BondiConv2.fixedUSlice D u := hPair ▸ hp
    have hx : p.2 ∈ Icc l h := hNative ▸ hxNative
    have hRadius : r (u,chart p.2) = ρ := by
      rw [← (hFields p.2 hx).1, ← hPair]
      exact congrArg Prod.snd he
    change φNative p = φ (u,invFunOn (fun x => r (u,x)) (Icc a b) ρ)
    rw [show φNative p = φNative (u,p.2) from congrArg φNative hPair,
      (hFields p.2 hx).2, ← hRadius, hMono.injOn.leftInvOn_invFunOn (hChart hx)]
  have hUnique : UniqueDiffOn ℝ J := by
    rw [hJIcc]
    exact uniqueDiffOn_Icc (hLocalMono ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh)
  have hUniqueFull : UniqueDiffOn ℝ (Icc (r (u,a)) (r (u,b))) :=
    uniqueDiffOn_Icc (hMono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab)
  refine ⟨hJIcc,hSub,?_⟩
  intro j hj ρ hρ
  rw [iteratedDerivWithin_congr hEq hρ]
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hSub hUnique hUniqueFull
    (hReg.of_le (by exact_mod_cast hj)) hρ]

/-- Graph nodes BN-05d and BN-05e ( §§4–5).
The four consecutive physical cone intervals cover the entire radial
image. Both the centre and the far endpoint are included, and each
interface belongs to both incident pieces. -/
theorem bn05_four_radial_images {a x₁ x₂ x₃ b : ℝ} {r : ℝ → ℝ}
    (h₁ : a ≤ x₁) (h₂ : x₁ ≤ x₂) (h₃ : x₂ ≤ x₃) (h₄ : x₃ ≤ b)
    (hCont : ContinuousOn r (Icc a b)) (hMono : MonotoneOn r (Icc a b)) :
    r '' Icc a x₁ ∪ r '' Icc x₁ x₂ ∪ r '' Icc x₂ x₃ ∪ r '' Icc x₃ b =
      Icc (r a) (r b) := by
  have hPartition :
      Icc a x₁ ∪ Icc x₁ x₂ ∪ Icc x₂ x₃ ∪ Icc x₃ b = Icc a b := by
    rw [Icc_union_Icc_eq_Icc h₁ h₂, Icc_union_Icc_eq_Icc (h₁.trans h₂) h₃,
      Icc_union_Icc_eq_Icc (h₁.trans (h₂.trans h₃)) h₄]
  rw [← image_union, ← image_union, ← image_union, hPartition]
  exact hCont.image_Icc_of_monotoneOn (h₁.trans (h₂.trans (h₃.trans h₄))) hMono

end CriticalCollapse.BnChainB
