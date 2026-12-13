module

public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.EpsChainB.IncomingConvergence

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph nodes BN-05e and BN-05d ( §§4–5).
On a retained subinterval of a native regional cone, the regional
Bondi jets on the full regional radial domain agree with the jets of
the common cone datum on its full radial domain. In particular, the outer
cut may be interior to the original exterior cone. -/
theorem bn05_clipped_bondi_jets {m : ℕ} {u a b c d l h : ℝ}
    {D : Set (ℝ × ℝ)} {rNative φNative r φ : ℝ × ℝ → ℝ} {chart : ℝ → ℝ}
    (hab : a < b) (hlh : l < h)
    (hNative : BondiConv2.fixedUSlice D u = Icc c d)
    (hClip : Icc l h ⊆ Icc c d)
    (hNativeMono : StrictMonoOn (fun x => rNative (u,x)) (Icc c d))
    (hNativeCont : ContinuousOn (fun x => rNative (u,x)) (Icc c d))
    (hMono : StrictMonoOn (fun x => r (u,x)) (Icc a b))
    (hChart : MapsTo chart (Icc l h) (Icc a b))
    (hFields : ∀ x ∈ Icc l h, rNative (u,x) = r (u,chart x) ∧
      φNative (u,x) = φ (u,chart x))
    (hNativeReg : ContDiffOn ℝ m (EpsChainB.incomingBondiScalar D rNative φNative u)
      (BondiConv2.fixedUSlice (Gt36.bondiMap rNative '' D) u))
    (hReg : ContDiffOn ℝ m (coneDatum u a b r φ) (Icc (r (u,a)) (r (u,b)))) :
    let J := BondiConv2.fixedUSlice (Gt36.bondiMap rNative '' D) u
    let S := Icc (rNative (u,l)) (rNative (u,h))
    let I := Icc (r (u,a)) (r (u,b))
    S ⊆ J ∧ S ⊆ I ∧
    ∀ j : ℕ, j ≤ m → ∀ ρ ∈ S,
      iteratedDerivWithin j (EpsChainB.incomingBondiScalar D rNative φNative u) J ρ =
        iteratedDerivWithin j (coneDatum u a b r φ) I ρ := by
  intro J S I
  let q := fun x => rNative (u,x)
  have hc : c ≤ l := (hClip ⟨le_rfl,hlh.le⟩).1
  have hd : h ≤ d := (hClip ⟨hlh.le,le_rfl⟩).2
  have hcd := hc.trans_lt (hlh.trans_le hd)
  have hJ : J = q '' Icc c d := by
    ext ρ
    constructor
    · rintro ⟨⟨v,x⟩,hp,he⟩
      change (v,rNative (v,x)) = (u,ρ) at he
      have hv : v = u := congrArg Prod.fst he
      subst v
      exact ⟨x, hNative ▸ hp, congrArg Prod.snd he⟩
    · rintro ⟨x,hx,rfl⟩
      have hx' : x ∈ BondiConv2.fixedUSlice D u := hNative.symm ▸ hx
      exact ⟨(u,x),hx',rfl⟩
  have hS : q '' Icc l h = S :=
    (hNativeCont.mono hClip).image_Icc_of_monotoneOn hlh.le
      (hNativeMono.monotoneOn.mono hClip)
  have hSJ : S ⊆ J := by
    rw [← hS,hJ]
    exact image_mono hClip
  have hSI : S ⊆ I := by
    rw [← hS]
    rintro ρ ⟨x,hx,rfl⟩
    change rNative (u,x) ∈ Icc (r (u,a)) (r (u,b))
    rw [(hFields x hx).1]
    exact ⟨hMono.monotoneOn ⟨le_rfl,hab.le⟩ (hChart hx) (hChart hx).1,
      hMono.monotoneOn (hChart hx) ⟨hab.le,le_rfl⟩ (hChart hx).2⟩
  have hEq : EqOn (EpsChainB.incomingBondiScalar D rNative φNative u)
      (coneDatum u a b r φ) S := by
    intro ρ hρ
    obtain ⟨x,hx,hxρ⟩ := hS.ge hρ
    have hPre : ∃ p ∈ D, Gt36.bondiMap rNative p = (u,ρ) := hSJ hρ
    let p := invFunOn (Gt36.bondiMap rNative) D (u,ρ)
    have hp : p ∈ D := invFunOn_mem hPre
    have he : (p.1,rNative p) = (u,ρ) := invFunOn_eq hPre
    have hv : p.1 = u := congrArg Prod.fst he
    have hPair : p = (u,p.2) := Prod.ext hv rfl
    have hxNative : p.2 ∈ BondiConv2.fixedUSlice D u := hPair ▸ hp
    have hxEq : p.2 = x := hNativeMono.injOn (hNative ▸ hxNative) (hClip hx) (by
      rw [← hPair]
      exact (congrArg Prod.snd he).trans hxρ.symm)
    change φNative p = φ (u,invFunOn (fun t => r (u,t)) (Icc a b) ρ)
    rw [show p = (u,x) from hPair.trans (congrArg (fun t => (u,t)) hxEq),
      (hFields x hx).2, ← hxρ]
    change φ (u,chart x) = φ (u,invFunOn (fun t => r (u,t)) (Icc a b) (rNative (u,x)))
    rw [(hFields x hx).1, hMono.injOn.leftInvOn_invFunOn (hChart hx)]
  have hUDS : UniqueDiffOn ℝ S :=
    uniqueDiffOn_Icc (hNativeMono (hClip ⟨le_rfl,hlh.le⟩) (hClip ⟨hlh.le,le_rfl⟩) hlh)
  have hUDJ : UniqueDiffOn ℝ J := by
    rw [hJ, hNativeCont.image_Icc_of_monotoneOn hcd.le hNativeMono.monotoneOn]
    exact uniqueDiffOn_Icc (hNativeMono ⟨le_rfl,hcd.le⟩ ⟨hcd.le,le_rfl⟩ hcd)
  have hUDI : UniqueDiffOn ℝ I :=
    uniqueDiffOn_Icc (hMono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab)
  refine ⟨hSJ,hSI,?_⟩
  intro j hj ρ hρ
  calc
    _ = iteratedDerivWithin j (EpsChainB.incomingBondiScalar D rNative φNative u) S ρ := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hSJ hUDS hUDJ (hNativeReg.of_le (by exact_mod_cast hj)) hρ]
    _ = iteratedDerivWithin j (coneDatum u a b r φ) S ρ :=
      iteratedDerivWithin_congr hEq hρ
    _ = _ := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hSI hUDS hUDI (hReg.of_le (by exact_mod_cast hj)) hρ]

end CriticalCollapse.BnChainB
