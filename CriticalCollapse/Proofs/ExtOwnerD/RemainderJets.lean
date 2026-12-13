module

public import CriticalCollapse.Proofs.ExtOwnerD.NormalRegularity
public import CriticalCollapse.Proofs.Cm232.Residual

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set
open scoped ContDiff

/-- The normal jets of the Taylor-subtracted scalar in and L207–209, with coefficients taken from the actual B-jets. -/
noncomputable def scalarRemainderJet (k : ℕ) (D : Set (ℝ × ℝ))
    (φ : ℝ × ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((partialV D)^[j] φ) p-
    Ren227.taylorVPart k (fun i u => ((partialV D)^[i] φ) (u,0)) j p

/-- The mixed jets of the same Taylor-subtracted field,. F2 identifies the coefficient derivatives with the mixed B-jets. -/
noncomputable def mixedScalarRemainderJet (k : ℕ) (I : Set ℝ) (D : Set (ℝ × ℝ))
    (φ : ℝ × ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  Cm232.mixedV I D j φ p-
    Ren227.taylorVPart k (fun i u => Cm232.mixedV I D i φ (u,0)) j p

/-- Graph node P52P-N:
Taylor polynomials have joint normal C1 regularity from continuous
coefficients, including when coefficient derivatives are only continuous. -/
theorem taylor_normalC1 {I J : Set ℝ} (k j : ℕ) (c : ℕ → ℝ → ℝ)
    (hc : ∀ i ≤ k, ContinuousOn (c i) I) :
    NormalC1 I J (Ren227.taylorVPart k c j) (Ren227.taylorVPart k c (j+1)) := by
  have hh : ∀ i ∈ Finset.range (k+1),
      NormalC1 I J
        (fun p => c i p.1*iteratedDeriv j (fun V : ℝ => V^i/(i.factorial:ℝ)) p.2)
        (fun p => c i p.1*iteratedDeriv (j+1) (fun V : ℝ => V^i/(i.factorial:ℝ)) p.2) := by
    intro i hi
    have hik : i ≤ k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
    have hp : ContDiff ℝ ∞ (fun V : ℝ => V^i/(i.factorial:ℝ)) := by fun_prop
    have hq := hp.continuous_iteratedDeriv j (by exact le_of_lt (by exact_mod_cast (WithTop.coe_lt_top j)))
    have hdq := hp.continuous_iteratedDeriv (j+1) (by exact le_of_lt (by exact_mod_cast (WithTop.coe_lt_top (j+1))))
    have hci : ContinuousOn (fun p : ℝ × ℝ => c i p.1) (I ×ˢ J) :=
      (hc i hik).comp continuous_fst.continuousOn (fun p hp => hp.1)
    refine ⟨hci.mul (hq.comp continuous_snd).continuousOn,
      hci.mul (hdq.comp continuous_snd).continuousOn,?_⟩
    intro p hpD
    have hd := (hp.differentiable_iteratedDeriv j
      (by exact_mod_cast (WithTop.coe_lt_top j)) p.2).hasDerivAt
    rw [← iteratedDeriv_succ] at hd
    exact (hd.const_mul (c i p.1)).hasDerivWithinAt
  exact normalC1_sum (Finset.range (k+1)) hh

/-- Graph node P52P-N, F1/F2: both
pure and mixed Taylor remainders vanish on B through order k. -/
theorem remainderJets_zero (k : ℕ) (I : Set ℝ) (D : Set (ℝ × ℝ))
    (φ : ℝ × ℝ → ℝ) {j : ℕ} (hj : j ≤ k) (u : ℝ) :
    scalarRemainderJet k D φ j (u,0)=0 ∧
      mixedScalarRemainderJet k I D φ j (u,0)=0 := by
  simp [scalarRemainderJet,mixedScalarRemainderJet,Ren227.taylorVPart_zero k _ hj]

/-- Graph node P52P-N, F2:
all lower Taylor remainder jets and mixed jets have their next jet as
jointly continuous normal derivative, with the complete top mixed range. -/
theorem remainderJets_normalC1 {k j : ℕ} {Λ : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) (h0 : (0:ℝ) ∈ J)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) (hj : j+1 ≤ k) :
    NormalC1 I J (scalarRemainderJet k (I ×ˢ J) φ j)
      (scalarRemainderJet k (I ×ˢ J) φ (j+1)) ∧
    NormalC1 I J (mixedScalarRemainderJet k I (I ×ˢ J) φ j)
      (mixedScalarRemainderJet k I (I ×ˢ J) φ (j+1)) := by
  let D := I ×ˢ J
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hC := (boundary_jets_contDiffOn hI hJ hIn hJn hs hrpos h0).1
  have hc : ∀ i ≤ k, ContinuousOn (fun u => ((partialV D)^[i] φ) (u,0)) I :=
    fun i hi => (hC i hi).continuousOn
  have hdc : ∀ i ≤ k, ContinuousOn (fun u => Cm232.mixedV I D i φ (u,0)) I := by
    intro i hi
    exact ((contDiffOn_one_iff_derivWithin hIU).mp (hC i hi)).2
  have hφj : ContDiffOn ℝ 1 ((partialV D)^[j] φ) D :=
    Calc.contDiffOn_iterate_partialV hs.2.1 j 1 (hs.2.2.2.2.1.of_le (by norm_cast; omega))
  have hN := (normalC1_of_contDiffOn hs.2.1 hφj).sub (taylor_normalC1 k j _ hc)
  have hM := (scalar_mixed_normalC1 hI hJ hIn hJn hs hrpos hj).sub (taylor_normalC1 k j _ hdc)
  refine ⟨hN.congr (fun p hp => rfl) ?_,hM⟩
  intro p hp
  simp only [scalarRemainderJet,Function.iterate_succ_apply']
  rfl

/-- Graph node P52P-N, top scalar:
the top Taylor remainder is exactly the top normal jet minus its B trace. -/
theorem scalarRemainderJet_top (k : ℕ) (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    scalarRemainderJet k D φ k p = ((partialV D)^[k] φ) p-
      ((partialV D)^[k] φ) (p.1,0) := by
  unfold scalarRemainderJet
  rw [Cm232.taylorVPart_shifted k _ (le_refl k)]
  simp

end CriticalCollapse.ExtOwnerD
