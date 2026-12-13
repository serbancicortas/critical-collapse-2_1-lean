module

public import CriticalCollapse.Proofs.Mt2Fix201.Main
public import CriticalCollapse.Proofs.CextO2.CentreTrace

@[expose] public section
namespace CriticalCollapse.Cext206
open Set Loc4 Loc4b ReadyD179 Znorm186 ZClass CextO2 Flat GtCt14
open scoped ENNReal

/-- Graph node CTX-NEAR, centre-trace Hölder input to MT2
: the actual U_J centre trace satisfies
[F'']_β ≤ Z₂(X), with the exact within-interval derivative at both ends.
Thus its C^{2,β} regularity requires no separate producer premise. -/
theorem ctxNear_centreTrace_holder_le {Λ α c δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F c δ) :
    holderSemi1 (α-1/2) (Icc c (c+δ))
      (iteratedDerivWithin 2 F (Icc c (c+δ))) ≤ zTwo α (deltaJ c δ) X := by
  let E := deltaJ c δ
  let I := Icc c (c+δ)
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_deltaJ c hδ
  have hI := uniqueDiffOn_Icc (show c < c+δ by linarith)
  have hmap : ∀ t ∈ I, ((0,t) : ℝ × ℝ) ∈ E := by
    intro t ht
    exact ⟨le_rfl,by positivity,by simpa using ht.1,by simpa using ht.2⟩
  have hF : EqOn F (fun t => X.2.2 (0,t)) I := by
    intro t ht
    have hc := hX.2.2.2.2.2.2.2 (0,t) ⟨hmap t ht,rfl⟩
    exact hc.2.2.2.2.1.symm
  have hsecond : ∀ t ∈ I, iteratedDerivWithin 2 F I t =
      partialV E (partialV E X.2.2) (0,t) := by
    intro t ht
    rw [iteratedDerivWithin_congr hF ht]
    exact secondWithin_verticalTrace hE hI hX.2.2.1 hmap ht
  have hw : zSemi α E (partialV E (partialV E X.2.2)) ≤ zTop 2 α E X.2.2 := by
    have ew : flatWordDerivative E [false,false] X.2.2 = partialV E (partialV E X.2.2) := rfl
    simpa only [ew,List.length_cons,List.length_nil,Nat.reduceAdd] using
      word_zSemi_le_zTop E α [false,false] X.2.2
  have hH : holderSemi (α-1/2) E (partialV E (partialV E X.2.2)) ≤ zTwo α E X :=
    (le_self_add.trans hw).trans le_add_self
  apply le_trans (b := holderSemi (α-1/2) E (partialV E (partialV E X.2.2))) ?_ hH
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  rw [hsecond x hx,hsecond y hy]
  have hne : ((0,x) : ℝ × ℝ) ≠ (0,y) := by intro h; exact hxy (Prod.mk.inj h).2
  have hh : ENNReal.ofReal (|partialV E (partialV E X.2.2) (0,x)-
      partialV E (partialV E X.2.2) (0,y)| / zDist (0,x) (0,y)^(α-1/2)) ≤
      holderSemi (α-1/2) E (partialV E (partialV E X.2.2)) := by
    exact le_iSup₂_of_le ((0,x) : ℝ × ℝ) (hmap x hx)
      (le_iSup₂_of_le ((0,y) : ℝ × ℝ) (hmap y hy) (le_iSup_of_le hne le_rfl))
  simpa only [zDist,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_add,Real.sqrt_sq_eq_abs] using hh

/-- Graph node CTX-NEAR, C^{2,β} trace finiteness: finite Z₂ of the normalized solution supplies the precise
Hölder premise consumed by CTX-MT2. -/
theorem ctxNear_centreTrace_holder_finite {Λ α c δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F c δ)
    (hZ2 : zTwo α (deltaJ c δ) X ≠ ⊤) :
    holderSemi1 (α-1/2) (Icc c (c+δ))
      (iteratedDerivWithin 2 F (Icc c (c+δ))) < ⊤ :=
  (ctxNear_centreTrace_holder_le hδ hX).trans_lt (lt_top_iff_ne_top.mpr hZ2)

end CriticalCollapse.Cext206
