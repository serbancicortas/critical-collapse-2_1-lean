module

public import CriticalCollapse.Proofs.BnChainD.UnshiftedConvergence
public import CriticalCollapse.Proofs.BnChainC.NearCentre

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC

/-- Graph nodes BNC09-06 and BNC09-07.
The fixed left strip and translated corner set cover the initial
transport curve. The moving terminal endpoint is parametrized by
clamping the ingoing coordinate and keeping the outgoing offset. -/
theorem bnc0907_initial_curve_jet_limit
    {a c d δ η : ℝ} {cn : ℕ → ℝ}
    (hδ : 0 < δ) (hδd : δ ≤ d) (hdη : d ≤ η)
    (hc : Tendsto cn atTop (𝓝 c)) {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} :
    let W : Set (ℝ × ℝ) :=
      {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} ∪
        (Icc 0 η ×ˢ Icc 0 η)
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    ContinuousOn (f ∘ bnc0906Translate c) W →
    TendstoUniformlyOn (fun n => fn n ∘ bnc0906Translate (cn n))
      (f ∘ bnc0906Translate c) atTop W →
    TendstoUniformlyOn fn f atTop L →
    TendstoUniformlyOn (fun n u => fn n (min u (cn n),min u (cn n)+δ/2))
      (fun u => f (u,u+δ/2)) atTop (Icc a c) := by
  intro W L hf hW hL
  let un := fun n u => min u (cn n)
  let zn := fun n u => (cn n-un n u,un n u+δ/2-cn n)
  let z := fun u => (c-u,u+δ/2-c)
  have hd := hδ.trans_le hδd
  have hcompact : IsCompact W := by
    have hbox : IsCompact (Icc 0 d ×ˢ Icc (-d) 0) := isCompact_Icc.prod isCompact_Icc
    refine (hbox.of_isClosed_subset ?_ ?_).union
      (isCompact_Icc.prod isCompact_Icc)
    · exact (isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
          ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
            (isClosed_le continuous_fst continuous_const)))
    · intro p hp
      change p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d at hp
      exact (show p ∈ Icc 0 d ×ˢ Icc (-d) 0 from
        ⟨⟨by linarith [hp.1,hp.2.1],hp.2.2.2⟩,
          ⟨by linarith [hp.2.1,hp.2.2.2],hp.1⟩⟩)
  have mem (x y : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) (hs : x+y=δ/2) : (x,y) ∈ W := by
    rcases le_total y 0 with hy | hy
    · exact Or.inl ⟨hy,by linarith,by linarith,hxd⟩
    · exact Or.inr ⟨⟨hx,hxd.trans hdη⟩,⟨hy,by linarith⟩⟩
  have hdist (n : ℕ) (u : ℝ) (hu : u ≤ c) : dist (z u) (zn n u) ≤ |cn n-c| := by
    have hchange : |(c-u)-(cn n-un n u)| ≤ |cn n-c| := by
      rcases le_total u (cn n) with h | h
      · have he : (c-u)-(cn n-un n u)=-(cn n-c) := by
          dsimp [un]
          rw [min_eq_left h]
          ring
        rw [he,abs_neg]
      · dsimp [un]
        rw [min_eq_right h,sub_self,sub_zero,abs_of_nonneg (sub_nonneg.mpr hu)]
        linarith [neg_le_abs (cn n-c)]
    have hy : u+δ/2-c-(un n u+δ/2-cn n) = -((c-u)-(cn n-un n u)) := by ring
    simpa only [z,zn,Prod.dist_eq,Real.dist_eq,hy,abs_neg,max_self] using hchange
  have cancel₀ (u : ℝ) : bnc0906Translate c (z u)=(u,u+δ/2) := by
    ext <;> dsimp [bnc0906Translate,z] <;> ring
  have cancel (n : ℕ) (u : ℝ) : bnc0906Translate (cn n) (zn n u)=(un n u,un n u+δ/2) := by
    ext <;> dsimp [bnc0906Translate,zn] <;> ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ρ hρ
  obtain ⟨e,he,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf) (ρ/2) (half_pos hρ)
  filter_upwards [Metric.tendsto_nhds.mp hc (min e (d/2)) (lt_min he (half_pos hd)),
    Metric.tendstoUniformlyOn_iff.mp hW (ρ/2) (half_pos hρ),
    Metric.tendstoUniformlyOn_iff.mp hL ρ hρ] with n hn hnW hnL u hu
  have hnear : |cn n-c| < min e (d/2) := by simpa only [Real.dist_eq] using hn
  have hdisplacement := hnear.trans_le (min_le_right _ _)
  by_cases hfar : u ≤ c-d/2
  · have hu' : u ≤ cn n := by linarith [(abs_lt.mp hdisplacement).1]
    have hp : (u,u+δ/2) ∈ L := by
      change ((a ≤ u ∧ u ≤ u+δ/2 ∧ u+δ/2 ≤ c) ∧ u+δ/2-u ≤ δ) ∧ u ≤ c-d/2
      exact ⟨⟨⟨hu.1,by linarith,by linarith⟩,by linarith⟩,hfar⟩
    simpa only [min_eq_left hu'] using hnL _ hp
  · have hzn : zn n u ∈ W := by
      apply mem _ _ (sub_nonneg.mpr (min_le_right _ _))
      · change cn n-min u (cn n) ≤ d
        rcases le_total u (cn n) with h | h
        · rw [min_eq_left h]
          linarith [(abs_lt.mp hdisplacement).2]
        · rw [min_eq_right h,sub_self]
          exact hd.le
      · change cn n-un n u+(un n u+δ/2-cn n)=δ/2
        ring
    have hz : z u ∈ W := mem (c-u) (u+δ/2-c) (sub_nonneg.mpr hu.2)
      (by linarith) (by ring)
    have ha := hcont _ hz _ hzn
      ((hdist n u hu.2).trans_lt (hnear.trans_le (min_le_left _ _)))
    have hb := hnW _ hzn
    simp only [Function.comp_def,cancel₀,cancel] at ha hb
    change dist (f (u,u+δ/2)) (fn n (un n u,un n u+δ/2)) < ρ
    exact (dist_triangle _ (f (bnc0906Translate c (zn n u))) _).trans_lt
      ((add_lt_add ha hb).trans_eq (add_halves ρ))

end CriticalCollapse.BnChainD
