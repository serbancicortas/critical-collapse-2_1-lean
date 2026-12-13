module

public import CriticalCollapse.Proofs.Pers259.InverseRadius

@[expose] public section
namespace CriticalCollapse.Pers270
open Set Filter Topology YClass

/-- The source Y class on a half-open interval, expressed by compact exhaustion: the
restrictions to [0,b], 0<b<ell, belong to Y and their Y norms are bounded.
All derivatives are within those source intervals. -/
def MemYOpen (α ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ b ∈ Ioo 0 ℓ, MemY α b f) ∧
    BddAbove ((fun b => yNorm α b f) '' Ioo 0 ℓ)

/-- The Y norm on [0,ell): supremum of the
norms on its increasing closed subintervals. This compact exhaustion is
also used for the source C2 norm and weighted quotients at L.101–104. -/
noncomputable def yOpenNorm (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun b => yNorm α b f) '' Ioo 0 ℓ)

/-- Graph node CTX-PERS, half-open datum carrier:
a uniform bound on all closed restrictions gives membership and the full
half-open Y norm bound. -/
theorem memYOpen_of_uniform {α ℓ C : ℝ} {f : ℝ → ℝ} (hC : 0 ≤ C)
    (h : ∀ b ∈ Ioo 0 ℓ, MemY α b f ∧ yNorm α b f ≤ C) :
    MemYOpen α ℓ f ∧ yOpenNorm α ℓ f ≤ C := by
  refine ⟨⟨fun b hb => (h b hb).1,⟨C,?_⟩⟩,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact (h b hb).2
  · apply Real.sSup_le _ hC
    rintro _ ⟨b,hb,rfl⟩
    exact (h b hb).2

/-- Graph node CTX-PERS, half-open datum regularity:
the compact-exhaustion Y carrier entails the required classical C2
regularity on the whole half-open interval, including its left endpoint. -/
theorem MemYOpen.contDiffOn {α ℓ : ℝ} {f : ℝ → ℝ} (hf : MemYOpen α ℓ f) :
    ContDiffOn ℝ 2 f (Ico 0 ℓ) := by
  intro x hx
  obtain ⟨b,hxb,hbℓ⟩ := exists_between hx.2
  have hb : b ∈ Ioo 0 ℓ := ⟨hx.1.trans_lt hxb,hbℓ⟩
  apply ((hf.1 b hb).1 x ⟨hx.1,hxb.le⟩).mono_of_mem_nhdsWithin
  have hm : Iio b ∈ 𝓝[Ico 0 ℓ] x := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb)
  exact mem_of_superset (inter_mem self_mem_nhdsWithin hm) (fun y hy => ⟨hy.1.1,hy.2.le⟩)

/-- Graph node CTX-PERS, interval datum locality:
equal representatives on the source interval have the same Y norm. -/
theorem yNorm_congr {α ℓ : ℝ} {f g : ℝ → ℝ} (he : EqOn f g (Icc 0 ℓ)) :
    yNorm α ℓ f = yNorm α ℓ g := by
  have hck : ckSet 2 ℓ f = ckSet 2 ℓ g := by
    ext z
    constructor
    · rintro ⟨j,hj,x,hx,rfl⟩
      exact ⟨j,hj,x,hx,congrArg abs (iteratedDerivWithin_congr he hx)⟩
    · rintro ⟨j,hj,x,hx,rfl⟩
      exact ⟨j,hj,x,hx,congrArg abs (iteratedDerivWithin_congr he hx).symm⟩
  have hw : wSet 2 α ℓ f = wSet 2 α ℓ g := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,rfl⟩
      refine ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,?_⟩
      rw [iteratedDerivWithin_congr he ⟨hx.le,hxℓ⟩,iteratedDerivWithin_congr he ⟨hy,hyℓ⟩]
    · rintro ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,rfl⟩
      refine ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,?_⟩
      rw [iteratedDerivWithin_congr he ⟨hx.le,hxℓ⟩,iteratedDerivWithin_congr he ⟨hy,hyℓ⟩]
  simp only [yNorm,ckNorm,ySemi,wSemi,hck,hw]

end CriticalCollapse.Pers270
