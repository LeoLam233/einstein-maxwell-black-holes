import TOD2_CORNER_GNC_ACTUAL_BASE_SCREEN_STATIONARITY_R3
import integration_tod3.StationaryActualCoordinateJets
import TOD2_REALIZATION_KN_PHYSICAL_SCALING_ACTUAL_CONNECTION_R2

/-! C30R L2093–L2096. Turn the true dη(∂v,·)=0 and constant
normalized κ into stationarity of the first angular GNC connection
data h₂,h₃ on the same characteristic sheet. Only tangent
derivatives of sheet equalities are taken. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open EMClassification.Tod3.StationaryPrimitive EMClassification.KNConverse
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def gncTangentAffine (x:SpaceTimeModel) (k:GIx) (t:ℝ) : SpaceTimeModel := x+t • eAxis k

theorem gnc_tangent_affine_derivative (x:SpaceTimeModel) (k:GIx) (t:ℝ) :
    HasDerivAt (gncTangentAffine x k) (eAxis k) t := by
  let L : ℝ→L[ℝ]SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (eAxis k)
  have A : HasFDerivAt (gncTangentAffine x k) L t := L.hasFDerivAt.const_add x
  simpa only [L,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using A.hasDerivAt

theorem gnc_actual_sheet_tangent_of_same_germ
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (x:SpaceTimeModel) (hx:x∈O) (r0:axisRead 1 x=0)
    (G:∀ y∈O,axisRead 1 y=0→f y=g y) (k:GIx) (hk:k≠1)
    (F:DifferentiableAt ℝ f x) (H:DifferentiableAt ℝ g x) :
    chartPartial f x k=chartPartial g x k := by
  have at0 : gncTangentAffine x k 0=x := by simp [gncTangentAffine]
  have c : Continuous (gncTangentAffine x k) := by
    unfold gncTangentAffine
    exact continuous_const.add (continuous_id.smul continuous_const)
  have b : ∀ᶠ t in 𝓝 (0:ℝ),gncTangentAffine x k t∈O :=
    (o.preimage c).mem_nhds (by change gncTangentAffine x k 0∈O; simpa only [at0] using hx)
  have Z (t:ℝ) : axisRead 1 (gncTangentAffine x k t)=0 := by
    have s : axisRead 1 (eAxis k)=0 := by simp [axisRead,eAxis,Ne.symm hk]
    unfold gncTangentAffine
    rw [map_add,map_smul,r0,s,smul_zero,zero_add]
  have E : (fun t=>f (gncTangentAffine x k t)) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>g (gncTangentAffine x k t)) := b.mono fun t ht=>G _ ht (Z t)
  have p : HasFDerivAt f (fderiv ℝ f x) (gncTangentAffine x k 0) := by
    rw [at0]
    exact F.hasFDerivAt
  have q : HasFDerivAt g (fderiv ℝ g x) (gncTangentAffine x k 0) := by
    rw [at0]
    exact H.hasFDerivAt
  have P := (HasFDerivAt.comp (f:=gncTangentAffine x k) (0:ℝ) p
    (gnc_tangent_affine_derivative x k 0).hasFDerivAt).hasDerivAt
  have Q := (HasFDerivAt.comp (f:=gncTangentAffine x k) (0:ℝ) q
    (gnc_tangent_affine_derivative x k 0).hasFDerivAt).hasDerivAt
  have K : deriv (f ∘ gncTangentAffine x k) 0=deriv (g ∘ gncTangentAffine x k) 0 := E.deriv_eq
  rw [P.deriv,Q.deriv] at K
  simpa only [chartPartial,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using K

theorem gnc_original_closed_normal_connection_forces_actual_h0_stationary
    (κ:ℝ) (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (x:SpaceTimeModel) (hx:x∈O) (r0:axisRead 1 x=0)
    (F:ContDiffOn ℝ ∞ f O) (B:ContDiffOn ℝ ∞ h2 O) (C:ContDiffOn ℝ ∞ h3 O)
    (S:∀ y∈O,gncScreenDet (g22 y) (g23 y) (g33 y)≠0)
    (norm:∀ y∈O,axisRead 1 y=0→f y= -2*κ)
    (Γ:∀ i:GIx,DifferentiableAt ℝ
      (fun z=>christoffel (gncActualRadialMetric f h2 h3 g22 g23 g33) z 0 i 0) x)
    (closed:∀ i:GIx,(i=2∨i=3)→
      chartPartial (fun z=>christoffel (gncActualRadialMetric f h2 h3 g22 g23 g33) z 0 i 0) x 0-
      chartPartial (fun z=>christoffel (gncActualRadialMetric f h2 h3 g22 g23 g33) z 0 0 0) x i=0) :
    chartPartial h2 x 0=0 ∧ chartPartial h3 x 0=0 := by
  let g := gncActualRadialMetric f h2 h3 g22 g23 g33
  let η := fun i z=>christoffel g z 0 i 0
  have parts (z:SpaceTimeModel) (hz:z∈O) (z0:axisRead 1 z=0) :
      η 0 z=κ ∧ η 2 z= -h2 z/2 ∧ η 3 z= -h3 z/2 := by
    obtain ⟨a,b,c⟩ := gnc_original_sheet_reads_nonaffinity_and_normal_connection f h2 h3
      g22 g23 g33 z z0 ((F.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
      ((B.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
      ((C.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp)) (S z hz)
    change η 0 z= -f z/2 at a
    rw [norm z hz z0] at a
    exact ⟨a.trans (by ring),b,c⟩
  have zeroA (i:GIx) (hi:i=2∨i=3) : chartPartial (η 0) x i=0 := by
    have e := gnc_actual_sheet_tangent_of_same_germ (η 0) (fun _=>κ)
      O o x hx r0 (fun z hz z0=>(parts z hz z0).1) i
      (by rcases hi with rfl|rfl <;> decide) (Γ 0) (differentiableAt_const κ)
    exact e.trans (by simp [chartPartial])
  have result (i:GIx) (hi:i=2∨i=3) (h:SpaceTimeModel→ℝ) (dh:DifferentiableAt ℝ h x)
      (H:∀ z∈O,axisRead 1 z=0→η i z=(-1/2)*h z) : chartPartial h x 0=0 := by
    have e := gnc_actual_sheet_tangent_of_same_germ (η i) (fun z=>(-1/2)*h z)
      O o x hx r0 H 0 (by decide) (Γ i) ((differentiableAt_const _).mul dh)
    rw [kn_scaling_actual_chart_partial h x (-1/2) 0 dh] at e
    have z := closed i hi
    change chartPartial (η i) x 0-chartPartial (η 0) x i=0 at z
    rw [zeroA i hi,sub_zero,e] at z
    linarith only [z]
  refine ⟨result 2 (by decide) h2 ((B.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)) ?_,
    result 3 (by decide) h3 ((C.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)) ?_⟩
  · intro z hz z0
    rw [(parts z hz z0).2.1]
    ring
  · intro z hz z0
    rw [(parts z hz z0).2.2]
    ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_sheet_tangent_of_same_germ
#print axioms EMClassification.WedgeEdge.gnc_original_closed_normal_connection_forces_actual_h0_stationary
