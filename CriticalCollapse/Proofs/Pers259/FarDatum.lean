module

public import CriticalCollapse.Proofs.Pers259.ConeTrace
public import CriticalCollapse.Proofs.Pers259.NearDatum
public import CriticalCollapse.Proofs.Pers259.DatumGlue

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 CextO3 BdBondi DoubleNull ZClass
open scoped ENNReal Pointwise

/-- Graph node GT-CT-PERS-L#J-open, O1/O3:
translation of a closed interval preserves finite Hölder seminorms of its within derivatives. -/
theorem holderSemi1_iterated_translate {n : ℕ} {α u c L : ℝ} {f : ℝ → ℝ}
    (hH : holderSemi1 α (Icc (u+c) (u+L))
      (iteratedDerivWithin n f (Icc (u+c) (u+L))) < ⊤) :
    holderSemi1 α (Icc c L)
      (iteratedDerivWithin n (fun x => f (u+x)) (Icc c L)) < ⊤ := by
  have he : u +ᵥ Icc c L = Icc (u+c) (u+L) := by
    ext t
    constructor
    · rintro ⟨y,hy,rfl⟩
      simp only [vadd_eq_add,mem_Icc]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    · intro ht
      exact ⟨t-u,⟨by linarith [ht.1],by linarith [ht.2]⟩,by simp [vadd_eq_add]⟩
  apply lt_of_le_of_lt (holderSemi1_le_of_pair_bound (C := (holderSemi1 α (Icc (u+c) (u+L))
    (iteratedDerivWithin n f (Icc (u+c) (u+L)))).toReal) ?_) ENNReal.ofReal_lt_top
  intro x hx y hy _
  simp only [iteratedDerivWithin_comp_const_add,he]
  have hh := Gc217.pair_of_holderSemi1 hH.ne
    (show u+x ∈ Icc (u+c) (u+L) from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (show u+y ∈ Icc (u+c) (u+L) from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  simpa only [add_sub_add_left_eq_sub] using hh

/-- Graph node GT-CT-PERS-L#J-open, O1: HOL on the
actual far rectangle supplies the alpha-Hölder second jet of the outgoing scalar trace. -/
theorem gtCtPersL_jOpen_far_datum_holder {Λ R a α K M τ u b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hτ : τ ∈ Ioo 0 a) (hu : 0 ≤ u) (huτ : u < τ) (hτb : τ < b) (hba : b < a)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) :
    holderSemi1 α (Icc ((τ-u)/2) (b-u))
      (iteratedDerivWithin 2 (fun x => φ (u,u+x)) (Icc ((τ-u)/2) (b-u))) < ⊤ := by
  let η := τ-u
  let Q := jOpenFar τ η (b-τ)
  have hη : 0 < η := sub_pos.mpr huτ
  have hητ : η ≤ τ := by dsimp [η]; linarith only [hu]
  have hQfin := Cext206.jOpenFar_topTwo_finite hdev hfill hb hd hNorm hα hM haR hτ hη hητ
    (sub_pos.mpr hτb) (by linarith only [hba] : τ+(b-τ) < a) hfin
  change topTwo α (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p)))
    (pullbackRhoT r) (pullbackRhoT φ) < ⊤ at hQfin
  have hQD : Q ⊆ D := jOpenFar_subset_development hfill hη.le (by linarith only [hba])
  have hU : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc (show 0 < τ-η+η/4 by dsimp [η]; linarith only [huτ,hu])).prod
    (uniqueDiffOn_Icc (show τ-η/2 < τ+(b-τ) by linarith only [hη,hτb]))
  have hacc : Q ⊆ closure (interior Q) := CtxHol.ctxHol_rectangle_closure_interior
    (show 0 < τ-η+η/4 by dsimp [η]; linarith only [huτ,hu])
    (show τ-η/2 < τ+(b-τ) by linarith only [hη,hτb])
  have hmap : ∀ x ∈ Icc (u+(τ-u)/2) (u+(b-u)), (u,x) ∈ Q := by
    intro x hx
    exact ⟨⟨hu,by dsimp [η]; linarith only [huτ]⟩,⟨by dsimp [η]; linarith only [hx.1],by linarith only [hx.2]⟩⟩
  have hρ : ∀ x ∈ rhoTDomain Q, η/8 ≤ x.1 := by
    intro x hx
    have hh := jOpenFar_separation hx
    change η/4 ≤ (x.2+x.1)-(x.2-x.1) at hh
    linarith only [hh]
  apply holderSemi1_iterated_translate (n := 2) (u := u) (c := (τ-u)/2) (L := b-u)
    (f := fun v => φ (u,v))
  exact vertical_scalar_holder_of_topTwo hU hacc
    (uniqueDiffOn_Icc (by linarith only [huτ,hτb] : u+(τ-u)/2 < u+(b-u)))
    (hdev.2.2.2.2.2.1.2.2.2.2.1.mono hQD) hmap ⟨by linarith only [hα.1],hα.2.le⟩
    (by positivity : 0 < η/8) hρ hQfin

/-- Graph node GT-CT-PERS-L#J-open, O1: the full outgoing
datum through the far endpoint belongs to 𝒴 in the original v parametrisation. -/
theorem gtCtPersL_jOpen_datum_memY {Λ R a α K M τ u b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hτ : τ ∈ Ioo 0 a) (hu : 0 ≤ u) (huτ : u < τ) (hτb : τ < b) (hba : b < a)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) :
    YClass.MemY α (b-u) (fun x => φ (u,u+x)) := by
  have hnear := gtCtPersL_jOpen_old_datum_memY hdev hfill hτ hα hfin ⟨hu,huτ⟩
  have hmap : ∀ x ∈ Icc ((τ-u)/2) (b-u), (u,u+x) ∈ D := by
    intro x hx
    have hp : (u,u+x) ∈ centreTriangle 0 b := ⟨hu,by linarith [hx.1],by linarith [hx.2]⟩
    exact (truncatedTriangle_subset_lowerRegion hdev hfill hba hp).2.2.2
  have hfar : ContDiffOn ℝ 2 (fun x => φ (u,u+x)) (Icc ((τ-u)/2) (b-u)) :=
    hdev.2.2.2.2.2.1.2.2.2.2.1.comp (by fun_prop) hmap
  exact gtCtPersL_jOpen_memY_glue (by linarith) (by linarith) (by linarith) (by linarith)
    hnear hfar (gtCtPersL_jOpen_far_datum_holder hdev hfill hb hd hNorm hα hM haR
      hτ hu huτ hτb hba hfin)

end CriticalCollapse.Pers259
