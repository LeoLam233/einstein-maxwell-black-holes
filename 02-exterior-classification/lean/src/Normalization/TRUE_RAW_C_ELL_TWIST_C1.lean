import TOD2_NORM_ACTUAL_FAR_TRANSVERSE_COEFFICIENT_RATE_FROM_PHASE_R3

/-! Regularity of the three values differentiated in the
two integral identities. It is C¹, not just pointwise
existence of a derivative; the raw fields require only
their original C² ordinary words on the fixed end. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4600000
local notation "E" => SpaceModel

theorem norm_actual_raw_C_ell_twist_C1_on_core
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (x:E)
    (W₀ W₁ W₂:ℝ) (w1:0≤W₁) (w2:0≤W₂)
    (F:NormWeightedCartesianJet f 0 x W₀ W₁ W₂)
    (B:∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x W₀ W₁ W₂)
    (H:∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x W₀ W₁ W₂) :
    let p := normActualStationaryRawPhaseField f b h
    normStationaryRawSmoothCore (p x)→
    (normNativePhaseMatrix (normStationaryRawNativeMetric (p x))).det<0→
    (∀i j:Fin 2,ContDiffAt ℝ 1 (fun y=>normActualRawPhaseC (p y) i j) x) ∧
    (∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>normActualNativeEllOfRawWords f b h y i) x) ∧
    ∀i:Ix4,ContDiffAt ℝ 1 (fun y=>normActualNativeTwistCutWords f b h y i) x := by
  intro p pcore gneg
  let S := {p:NormStationaryRawPhase|normStationaryRawSmoothCore p}
  have O : IsOpen S := norm_actual_stationary_raw_smooth_core_isOpen
  have P : ContDiffAt ℝ 1 p x := by
    unfold p normActualStationaryRawPhaseField
    refine (F.reg.of_le (by decide)).prodMk ((contDiffAt_pi.mpr (fun i=>(B i).reg.of_le (by decide))).prodMk ?_)
    exact contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>(H i j).reg.of_le (by decide)))
  obtain ⟨U,V⟩ := norm_actual_stationary_C_ell_common_raw_smooth_domain
  have c (i j:Fin 2) : ContDiffAt ℝ 1 (fun y=>normActualRawPhaseC (p y) i j) x :=
    ((((U i j) (p x) pcore).contDiffAt (O.mem_nhds pcore)).of_le (by simp)).comp x P
  have e (i:Fin 2) (j k:Ix3) :
      ContDiffAt ℝ 1 (fun y=>normActualRawPhaseEllRow (p y) i j k) x :=
    ((((V i j k) (p x) pcore).contDiffAt (O.mem_nhds pcore)).of_le (by simp)).comp x P
  have db (j k:Ix3) : ContDiffAt ℝ 1 (fun y=>normStationaryActualShiftCurl b y j k) x :=
    (norm_actual_shift_curl_first_ordinary_prices b x
      (fun i=>if i=2 then 1 else 0) W₀ W₁ W₂ B j k).1
  refine ⟨c,fun i=>?_,fun i=>?_⟩
  · unfold normActualNativeEllOfRawWords
    exact ContDiffAt.sum (fun j _=>ContDiffAt.sum (fun k _=>(e i j k).mul (db j k)))
  · let g := fun y=>normStationaryRawNativeMetric (p y)
    have gEq : g=normActualRawPhaseNativeLinear ∘ p :=
      funext (fun y=>(norm_actual_raw_phase_native_matrix_read (p y)).symm)
    have gc : ContDiffAt ℝ 1 g x := gEq.symm ▸ normActualRawPhaseNativeLinear.contDiff.contDiffAt.comp x P
    let T := {G:NormNativePhaseEntries|(normNativePhaseMatrix G).det<0}
    have entries (a b:Ix4) : ContDiff ℝ ∞ (fun G:NormNativePhaseEntries=>G a b) := by
      let L₁ : NormNativePhaseEntries→L[ℝ](Ix4→ℝ) := ContinuousLinearMap.proj a
      let L₂ : (Ix4→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj b
      exact (L₂.comp L₁).contDiff
    have Gc : Continuous (fun G:NormNativePhaseEntries=>(normNativePhaseMatrix G).det) :=
      continuousOn_univ.mp (actualMatrix_det_contDiffOn univ normNativePhaseMatrix
        (fun a b=>(entries a b).contDiffOn)).continuousOn
    have To : IsOpen T := isOpen_lt Gc continuous_const
    have Tg : g x∈T := gneg
    have a (j k:Ix4) : ContDiffAt ℝ 1
        (fun y=>normActualHodgeCoefficient (normNativePhaseMatrix (g y)) 0 i j k) x := by
      have q := norm_actual_hodge_coefficient_smooth_on_negative_determinant T normNativePhaseMatrix
        (fun a b=>(entries a b).contDiffOn) (fun _ hx=>hx) 0 i j k
      exact (((q (g x) Tg).contDiffAt (To.mem_nhds Tg)).of_le (by simp)).comp x gc
    have k (j l:Ix4) : ContDiffAt ℝ 1 (fun y=>normActualNormalizedKillingTwoOnCut f b y j l) x :=
      (norm_actual_normalized_Killing_two_all_cut_words f b x
        (fun i=>if i=2 then 1 else 0) W₀ W₁ W₂ w1 w2 F B j l).1
    have eq : (fun y=>normActualNativeTwistCutWords f b h y i)=
        (fun y=>∑j:Ix4,∑l:Ix4,normActualHodgeCoefficient (normNativePhaseMatrix (g y)) 0 i j l*
          normActualNormalizedKillingTwoOnCut f b y j l) := by
      funext y
      unfold normActualNativeTwistCutWords
      exact norm_actual_hodge_same_input_two_form_linear_coefficients _ _ 0 i
    rw [eq]
    exact ContDiffAt.sum (fun j _=>ContDiffAt.sum (fun l _=>(a j l).mul (k j l)))

end
end EMClassification
#print axioms EMClassification.norm_actual_raw_C_ell_twist_C1_on_core
