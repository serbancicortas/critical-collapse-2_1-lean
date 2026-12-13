module

public import CriticalCollapse.Proofs.Inv.FieldClasses
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- The corner rectangle in the coordinates x=u_e-u, y=v-u_e,
,185,197: R=[0,x'] times [0,y']. -/
def cornerRectangle (x y : ℝ) : Set (ℝ × ℝ) := Icc 0 x ×ˢ Icc 0 y

/-- The supremum of a continuous jet-size profile over R_lambda,
. Scaling the fixed rectangle also includes lambda=0. -/
noncomputable def cornerEnvelope (x y : ℝ) (g : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => g (t*p.1,t*p.2)) '' cornerRectangle x y)

/-- Graph node BNC09-03, continuity step:
the scaled rectangles remain in the full rectangle. -/
theorem bnc0903_scale_mem {x y t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ cornerRectangle x y) :
    (t*p.1,t*p.2) ∈ cornerRectangle x y := by
  exact ⟨⟨mul_nonneg ht.1 hp.1.1,
    (mul_le_of_le_one_left hp.1.1 ht.2).trans hp.1.2⟩,
    ⟨mul_nonneg ht.1 hp.2.1,
    (mul_le_of_le_one_left hp.2.1 ht.2).trans hp.2.2⟩⟩

/-- Graph node BNC09-03, continuity step:
the supremum of any continuous jet profile on R_lambda is continuous in
lambda, using only continuity on the closed source rectangle. -/
theorem bnc0903_envelope_continuous {x y : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (cornerRectangle x y)) :
    ContinuousOn (cornerEnvelope x y g) (Icc (0:ℝ) 1) := by
  let R := cornerRectangle x y
  let T := Icc (0:ℝ) 1
  let scale : T × R → R := fun z =>
    ⟨(z.1.1*z.2.1.1,z.1.1*z.2.1.2),bnc0903_scale_mem z.1.2 z.2.2⟩
  have hs : Continuous scale := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.subtype_val.mul continuous_snd.subtype_val.fst).prodMk
      (continuous_fst.subtype_val.mul continuous_snd.subtype_val.snd))
  have hgr : Continuous (fun p : R => g p.1) := hg.domRestrict
  have hcomp : Continuous (fun z : T × R => g (scale z).1) := hgr.comp hs
  have hR : IsCompact (univ : Set R) := by
    have hc : IsCompact R := isCompact_Icc.prod isCompact_Icc
    exact isCompact_iff_compactSpace.mp hc |>.isCompact_univ
  have h := hR.continuous_sSup (f := fun t p => g (scale (t,p)).1) hcomp
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert h using 1
  ext t
  unfold cornerEnvelope
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,mem_univ _,rfl⟩
  · rintro ⟨p,_,rfl⟩
    exact ⟨p.1,p.2,rfl⟩

/-- Graph node BNC09-03, continuity step:
at lambda=0 the envelope is precisely the corner jet size. -/
theorem bnc0903_envelope_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (g : ℝ × ℝ → ℝ) : cornerEnvelope x y g 0 = g (0,0) := by
  have hn : (cornerRectangle x y).Nonempty := ⟨(0,0),⟨⟨le_rfl,hx⟩,⟨le_rfl,hy⟩⟩⟩
  simp [cornerEnvelope, hn.image_const]

/-- Graph node BNC09-03, continuity step:
each point of a scaled rectangle is bounded by the corresponding envelope. -/
theorem bnc0903_le_envelope {x y t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (cornerRectangle x y)) (ht : t ∈ Icc (0:ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ cornerRectangle x y) :
    g (t*p.1,t*p.2) ≤ cornerEnvelope x y g t := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => g (t*p.1,t*p.2))
      (cornerRectangle x y) :=
    hg.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)).continuousOn (fun _ hp => bnc0903_scale_mem ht hp)
  exact le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image hc)
    (mem_image_of_mem _ hp)

/-- Graph node BNC09-03, closing step:
a continuous size starting below K cannot first reach 2K if, whenever it
is below 4K, the estimates improve it to K+e with e<K. -/
theorem bnc0903_continuity_close {N : ℝ → ℝ} {K e : ℝ}
    (hN : ContinuousOn N (Icc (0:ℝ) 1)) (hK : 0 < K)
    (h0 : N 0 ≤ K) (he : e < K)
    (hstep : ∀ t ∈ Icc (0:ℝ) 1, N t ≤ 4*K → N t ≤ K+e) :
    ∀ t ∈ Icc (0:ℝ) 1, N t < 2*K := by
  intro t ht
  by_contra h
  have hlarge : 2*K ≤ N t := le_of_not_gt h
  obtain ⟨s,hs,hsN⟩ := intermediate_value_Icc ht.1
    (hN.mono (Icc_subset_Icc le_rfl ht.2))
    (show 2*K ∈ Icc (N 0) (N t) from ⟨by linarith,hlarge⟩)
  have hsmall := hstep s ⟨hs.1,hs.2.trans ht.2⟩ (by rw [hsN]; linarith)
  rw [hsN] at hsmall
  linarith

end CriticalCollapse.B03265
