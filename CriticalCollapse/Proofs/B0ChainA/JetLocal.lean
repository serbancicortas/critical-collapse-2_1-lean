module

public import CriticalCollapse.Proofs.B0ChainA.ConeTransport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0.Hyp51

/-- Graph node B0-JET#rigidity-induction:
a positive source weight implies vanishing at the singular endpoint.
The bound is needed only on the source half-open u interval. -/
theorem jet_limit_of_weight {a C β : ℝ} (ha : a < 0) (hβ : 0 < β)
    {f : ℝ → ℝ} (hb : ∀ u ∈ Ico a 0, |f u| ≤ C * |u| ^ β) :
    Tendsto f (𝓝[<] 0) (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => C * |u| ^ β) (𝓝[<] 0) (𝓝 0) := by
    have habs : Tendsto (fun u : ℝ => |u|) (𝓝[<] 0) (𝓝 0) := by
      simpa only [abs_zero] using
        (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hh := (habs.rpow_const_nhds_zero hβ).const_mul C
    simpa only [abs_zero,mul_zero] using hh
  exact squeeze_zero_norm' (by
    filter_upwards [Ico_mem_nhdsLT ha] with u hu
    simpa only [Real.norm_eq_abs] using hb u hu) ht

/-- Graph nodes B0-JET#rigidity-induction and B0-JET:
complete source-domain rigidity from local C3/C4 solutions, order-zero matching,
and the source pure-jet decay bounds. All local transport identities and every
homogeneous difference equation are derived in the proof. The derivative domains
in the conclusion are the supplied domains themselves, not replacement half strips.
No initial transverse-jet agreement, C4 scalar regularity or C5 radius regularity
is assumed. -/
theorem jet_rigidity_local {a Λ w C : ℝ} (ha : a < 0) (hw : 0 < w)
    (D : Fin 2 → Set (ℝ × ℝ)) (r l φ : Fin 2 → ℝ × ℝ → ℝ)
    (hlocal : ∀ s : Fin 2, ∀ u ∈ Ico a 0, ∃ Q : Rectangle,
      (u,0) ∈ Q.domain ∧ Inputs Q Λ (r s) (l s) (φ s) ∧
      D s =ᶠ[𝓝 (u,0)] Q.domain ∧ Q.I =ᶠ[𝓝 u] Ico a 0)
    (hzero : ∀ u ∈ Ico a 0,
      r 1 (u,0) = r 0 (u,0) ∧ φ 1 (u,0) = φ 0 (u,0) ∧ l 1 (u,0) = l 0 (u,0))
    (hr0 : ∀ u ∈ Ico a 0, |r 0 (u,0)| ≤ C * |u|)
    (hR : ∀ s : Fin 2, ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico a 0,
      |(partialV (D s))^[m] (r s) (u,0)| ≤ C * |u| ^ ((m : ℝ) * w + 1))
    (hPL : ∀ s : Fin 2, ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ u ∈ Ico a 0,
      |(partialV (D s))^[m] (φ s) (u,0)| ≤ C * |u| ^ ((m : ℝ) * w) ∧
      |(partialV (D s))^[m] (l s) (u,0)| ≤ C * |u| ^ ((m : ℝ) * w)) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico a 0,
      (partialV (D 1))^[m] (r 1) (u,0) -
        (partialV (D 0))^[m] (r 0) (u,0) = 0 ∧
      (m ≤ 3 →
        ((partialV (D 1))^[m] (φ 1) (u,0) -
          (partialV (D 0))^[m] (φ 0) (u,0) = 0) ∧
        ((partialV (D 1))^[m] (l 1) (u,0) -
          (partialV (D 0))^[m] (l 0) (u,0) = 0)) := by
  let J : Fin 2 → C0Jet := fun s => actualJetOn (D s) (Ico a 0)
    (r s) (l s) (φ s) (fun u => (u,0))
  let R4 : Fin 2 → ℝ → ℝ := fun s u => (partialV (D s))^[4] (r s) (u,0)
  have hT (s : Fin 2) := jet_transport_local (hlocal s)
  have hRjet (s : Fin 2) (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
      jetR (J s) (R4 s) m = fun u => (partialV (D s))^[m] (r s) (u,0) := by
    interval_cases m <;> rfl
  have hPjet (s : Fin 2) (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
      jetP (J s) m = fun u => (partialV (D s))^[m] (φ s) (u,0) := by
    interval_cases m <;> rfl
  have hLjet (s : Fin 2) (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
      jetL (J s) m = fun u => (partialV (D s))^[m] (l s) (u,0) := by
    interval_cases m <;> rfl
  have hbase : ∀ u ∈ Ico a 0,
      (J 1).r u = (J 0).r u ∧ (J 1).rU u = (J 0).rU u ∧
      (J 1).phiU u = (J 0).phiU u ∧ (J 1).Om u = (J 0).Om u := by
    intro u hu
    have hI : UniqueDiffWithinAt ℝ (Ico a 0) u :=
      (Calc.uniqueDiffOn_of_ordConnected ordConnected_Ico
        ⟨a,⟨le_rfl,ha⟩,a/2,⟨by linarith,by linarith⟩,by linarith⟩) u hu
    have hr1 := ((hT 1).2.1 u hu).1
    have hp1 := ((hT 1).2.1 u hu).2
    have hr1' : HasDerivWithinAt (fun s => r 0 (s,0)) ((J 1).rU u) (Ico a 0) u :=
      hr1.congr (fun s hs => (hzero s hs).1.symm) (hzero u hu).1.symm
    have hp1' : HasDerivWithinAt (fun s => φ 0 (s,0)) ((J 1).phiU u) (Ico a 0) u :=
      hp1.congr (fun s hs => (hzero s hs).2.1.symm) (hzero u hu).2.1.symm
    refine ⟨(hzero u hu).1,?_,?_,?_⟩
    · exact (hr1'.derivWithin hI).symm.trans (((hT 0).2.1 u hu).1.derivWithin hI)
    · exact (hp1'.derivWithin hI).symm.trans (((hT 0).2.1 u hu).2.derivWithin hI)
    · change Real.exp (l 1 (u,0)) = Real.exp (l 0 (u,0))
      rw [(hzero u hu).2.2]
  have hrlim : Tendsto (J 0).r (𝓝[<] 0) (𝓝 0) := by
    apply jet_limit_of_weight (β := 1) ha (by norm_num)
    simpa only [Real.rpow_one, J, actualJetOn] using hr0
  have hh := jet_finiteRigidity J R4 (hT 0).1 (fun u hu => ((hT 0).2.1 u hu).1)
    hbase (fun s => (hT s).2.2.1)
    (fun s m hm1 hm4 u hu => by
      rw [hRjet s m hm1 hm4]
      exact (hT s).2.2.2.1 m hm1 hm4 u hu)
    (fun s m hm1 hm3 u hu => by
      rw [hPjet s m hm1 hm3,hLjet s m hm1 hm3]
      exact (hT s).2.2.2.2 m hm1 hm3 u hu)
    hrlim
    (fun s m hm1 hm4 => by
      rw [hRjet s m hm1 hm4]
      apply jet_limit_of_weight ha _ (hR s m hm1 hm4)
      have hm : (0 : ℝ) < m := by exact_mod_cast hm1
      positivity)
    (fun s m hm1 hm3 => by
      rw [hPjet s m hm1 hm3,hLjet s m hm1 hm3]
      have hm : (0 : ℝ) < m := by exact_mod_cast hm1
      exact ⟨jet_limit_of_weight ha (mul_pos hm hw) (fun u hu => (hPL s m hm1 hm3 u hu).1),
        jet_limit_of_weight ha (mul_pos hm hw) (fun u hu => (hPL s m hm1 hm3 u hu).2)⟩)
  intro m hm1 hm4 u hu
  have hh' := hh m hm1 hm4 u hu
  rw [hRjet 1 m hm1 hm4,hRjet 0 m hm1 hm4] at hh'
  refine ⟨hh'.1,?_⟩
  intro hm3
  have hp := hh'.2 hm3
  rw [hPjet 1 m hm1 hm3,hPjet 0 m hm1 hm3,
    hLjet 1 m hm1 hm3,hLjet 0 m hm1 hm3] at hp
  exact hp

end CriticalCollapse.B0ChainA
