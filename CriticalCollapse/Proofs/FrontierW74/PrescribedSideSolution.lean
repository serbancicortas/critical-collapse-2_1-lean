module

public import CriticalCollapse.Proofs.FrontierW74.SideInterior
public import CriticalCollapse.Proofs.RrChainC.FirstStripActualCorrectedSide
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set GammaCe RrChainB RrChainC

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§3.3–3.4). The corrected
fields using the inverse of the full outgoing interval solve the
order-three equations within either open side. Restriction preserves
the fields and the closure of the interior. -/
theorem rr64b2Sides_prescribedSideSolution {a b eps Λ m z : ℝ}
    (C : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    {S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ S Ω r φ) (hNeg : ∀ p ∈ S, p.2 < 0)
    (hCl : S ⊆ closure (interior S)) :
    let q := 1/(2*m)
    let Q := fun v : ℝ => -|v|^q
    let v := outgoingPowerInverse m
    let H := fun t => eps*(2-eps)*Real.log (2*partialV C.domain C.radius (a,t))
    let E := fun t => if Q a < t then H (v t) else H (v (Q a))
    let F := renormalizedV E (Q b)
    let J := Icc z (Q b)
    let g := F ∘ Q
    z < Q a → (∀ p ∈ S, Q p.2 ∈ J) →
    ∀ O : Set ℝ, O = Iio a ∨ O = Ioi a →
      let A := S ∩ Prod.snd ⁻¹' O
      let T := (fun p : ℝ × ℝ => (p.1,g p.2)) '' A
      let w := fun p : ℝ × ℝ => (p.1,v (Function.invFunOn F J p.2))
      let Ωhat := fun p => Ω (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (Function.invFunOn F J p.2)))
      let rhat := r ∘ w
      let φhat := φ ∘ w
      IsDoubleNullSolution 3 Λ T Ωhat rhat φhat ∧ T ⊆ closure (interior T) := by
  intro q Q v H E F J g hz hSJ O hO A T w Ωhat rhat φhat
  have hq : 0 < q := by dsimp only [q]; positivity
  have ha := C.hab.trans hb
  have hQ : StrictMonoOn Q (Iio 0) := by
    intro x hx y hy hxy
    dsimp only [Q]
    rw [abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) hq)
  have hQab := hQ ha hb C.hab
  have hE₁ : ContinuousOn E (Icc (Q a) (Q b)) :=
    (rrF1T2_matchingConePowerAnomaly C hb hm).1.continuousOn
  have hE₀ : ContinuousOn E (Icc z (Q a)) :=
    continuousOn_const.congr fun _ ht => ite_eq_right (not_lt_of_ge ht.2)
  have hEC : ContinuousOn E J := by
    dsimp only [J]
    rw [← Icc_union_Icc_eq_Icc hz.le hQab.le]
    exact hE₀.union_of_isClosed hE₁ isClosed_Icc isClosed_Icc
  have hDer (x : ℝ) (hx : x ∈ J) : HasDerivWithinAt F (Real.exp (E x)) J x :=
    rrF1ChDef_hasDerivWithinAt hEC hx
  have hFC : ContinuousOn F J := fun x hx => (hDer x hx).continuousWithinAt
  have hFM : StrictMonoOn F J := by
    apply strictMonoOn_of_deriv_pos (convex_Icc z (Q b)) hFC
    intro x hx
    have hx' : x ∈ Ioo z (Q b) := by simpa only [J,interior_Icc] using hx
    rw [(hDer x (interior_subset hx)).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2) |>.deriv]
    exact Real.exp_pos _
  have hOp : IsOpen O := by rcases hO with rfl | rfl; exact isOpen_Iio; exact isOpen_Ioi
  have hA : UniqueDiffOn ℝ A := hSol.2.1.inter (hOp.preimage continuous_snd)
  have hSolA := Model2.isDoubleNullSolution_mono hSol (inter_subset_left : A ⊆ S) hA
  have hClA : A ⊆ closure (interior A) := by
    intro p hp
    change p ∈ S ∩ Prod.snd ⁻¹' O at hp
    have ho : IsOpen ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' O) := hOp.preimage continuous_snd
    have h := mem_closure_iff.mp (hCl hp.1)
    apply mem_closure_iff.mpr
    intro V hVo hpV
    obtain ⟨x,hx,hint⟩ := h (V ∩ Prod.snd ⁻¹' O) (hVo.inter ho) ⟨hpV,hp.2⟩
    exact ⟨x,hx.1,interior_maximal (inter_subset_inter_left _ interior_subset)
      (isOpen_interior.inter ho) ⟨hint,hx.2⟩⟩
  let I := Q ⁻¹' J ∩ Iio (0:ℝ)
  have hI : MapsTo Prod.snd A I := fun p hp => ⟨hSJ p hp.1,hNeg p hp.1⟩
  have hQC : Continuous Q :=
    (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).neg
  have hg : ContinuousOn g I := hFC.comp hQC.continuousOn (fun _ hx => hx.1)
  have hgM : StrictMonoOn g I := fun x hx y hy hxy => hFM hx.1 hy.1 (hQ hx.2 hy.2 hxy)
  have hClT : T ⊆ closure (interior T) := rr64b2Sides_closureInteriorInOutgoingChart hClA hI hg hgM
  suffices h : IsDoubleNullSolution 3 Λ T Ωhat rhat φhat by exact ⟨h,hClT⟩
  have fromSide (l k : ℝ) (hLK : l < k) (hSub : Icc l k ⊆ J)
      (hSide : Icc l k ⊆ Iic (Q a) ∨ Icc l k ⊆ Ici (Q a))
      (hAS : ∀ p ∈ A, Q p.2 ∈ Icc l k) : IsDoubleNullSolution 3 Λ T Ωhat rhat φhat := by
    have hnt : (Icc l k).Nontrivial :=
      ⟨l,⟨le_rfl,hLK.le⟩,k,⟨hLK.le,le_rfl⟩,hLK.ne⟩
    obtain ⟨hS,_⟩ := rr64b2Sides_actualCorrectedSolution C hb hm (S := A) (J := Icc l k)
      hSolA (fun p hp => hNeg p hp.1) ordConnected_Icc hnt
      hz.le hSub hSide hAS
    dsimp only at hS
    let j := Function.invFunOn F (Icc l k)
    let w₀ := fun p : ℝ × ℝ => (p.1,v (j p.2))
    let O₀ := fun p => Ω (w₀ p)/(q*(-(w₀ p).2)^(q-1)*Real.exp (E (j p.2)))
    have hInv : EqOn (Function.invFunOn F J) j (Prod.snd '' T) := by
      rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      change Function.invFunOn F J (F (Q p.2)) = Function.invFunOn F (Icc l k) (F (Q p.2))
      rw [hFM.injOn.leftInvOn_invFunOn (hSub (hAS p hp)), (hFM.injOn.mono hSub).leftInvOn_invFunOn (hAS p hp)]
    have hW : EqOn w w₀ T := fun _ hp => Prod.ext rfl (congrArg v (hInv (mem_image_of_mem _ hp)))
    have hΩ : EqOn Ωhat O₀ T := by
      intro p hp
      dsimp only [Ωhat,O₀]
      rw [hW hp,hInv (mem_image_of_mem _ hp)]
    exact GarfProv.solution_congr hΩ (fun _ hp => congrArg r (hW hp)) (fun _ hp => congrArg φ (hW hp)) hS
  rcases hO with hO | hO
  · apply fromSide z (Q a) hz (Icc_subset_Icc le_rfl hQab.le) (Or.inl fun _ ht => ht.2)
    intro p hp
    have h : p.2 ∈ O := hp.2
    rw [hO] at h
    exact ⟨(hSJ p hp.1).1,(hQ (hNeg p hp.1) ha h).le⟩
  · apply fromSide (Q a) (Q b) hQab (Icc_subset_Icc hz.le le_rfl) (Or.inr fun _ ht => ht.1)
    intro p hp
    have h : p.2 ∈ O := hp.2
    rw [hO] at h
    exact ⟨(hQ ha (hNeg p hp.1) h).le,(hSJ p hp.1).2⟩

end CriticalCollapse.FrontierW74
