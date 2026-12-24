import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R8
import TOD4_TOD5_S1_ACTUAL_THE_ACTUAL_NONLINEAR_NATIVE_PRODUCT_PAYS_ITS_OWN_SMOOTH_OLD_CUT_HEIGHT_AND_EXACT_POSITIVE_CONORMAL_R3
import TOD4_TOD5_S1_ACTUAL_NONNEGATIVE_ORIGINAL_FUTURE_CONORMAL_FORCES_A_WEAKLY_SPACELIKE_TRUE_HEIGHT_TANGENT_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 7100000 in
/-- Use the exact old contact field of a raw written weak
room. The interior active set is open by continuity of the
same height, so the nearby physical events really are on
the original old cut. Its nonlinear product differential
therefore reads the true smooth jet and strict conormal.
No other smooth graph is selected to control the slope. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_strict_interior_weak_height_owns_the_old_cut_smooth_jet_and_physical_conormal
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (x : SpaceModel) (X : x∈N.Z) :
    let u := W.h∘e.symm
    let G := coordTensor H.g N.m
    let V' := writtenTime H.timeDirection N.m
    let z := N.F (u x,x)
    let J := fderiv ℝ N.F (u x,x)
    N.lo x<u x → u x<N.hi x →
    ContDiffAt ℝ ∞ u x ∧
    (∀ v : ℝ×SpaceModel,ChartCausal G V' z (J v)→0<v.1-fderiv ℝ u x v.2) ∧
    ∀ v : SpaceModel,0≤chartB G z (J (fderiv ℝ u x v,v)) (J (fderiv ℝ u x v,v)) := by
  intro u G V' z J L R
  let Q := N.Z∩{y|N.lo y<N.hi y}
  have QO : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro y Y
    have A := (N.lo_smooth.continuousOn y Y.1).continuousAt (N.Zo.mem_nhds Y.1)
    have B := (N.hi_smooth.continuousOn y Y.1).continuousAt (N.Zo.mem_nhds Y.1)
    exact (N.Zo.eventually_mem Y.1).and (A.eventually_lt B Y.2)
  have XC : x∈Q := ⟨X,L.trans R⟩
  have read (y : SpaceModel) (Y : y∈Q) :
      e.symm y∈D∩W.O ∧ W.lo (e.symm y)=N.lo y ∧ W.hi (e.symm y)=N.hi y := by
    have Yo : e.symm y∈W.O := by rw [N.Oread]; exact ⟨y,Y.1,rfl⟩
    have Yt := N.ZE Y.1
    have eq : e (e.symm y)=y := e.right_inv Yt
    have DY := (N.visible _ Yo).1
    rw [eq] at DY
    have Yw := N.ends (e.symm y)
    rw [eq] at Yw
    exact ⟨⟨DY.mpr Y.2,Yo⟩,Yw⟩
  have uC : ContinuousOn u Q := W.hC.comp (e.continuousOn_symm.mono (fun _ Y=>N.ZE Y.1))
    (fun y Y=>⟨subset_closure (read y Y).1.1,(read y Y).1.2⟩)
  have uc : ContinuousAt u x := (uC x XC).continuousAt (QO.mem_nhds XC)
  have j (y : SpaceModel) (Y : y∈Q) : (u y,y)∈W.J×ˢN.Z :=
    ⟨N.heightInClock _ ⟨subset_closure (read y Y).1.1,(read y Y).1.2⟩,Y.1⟩
  let C := extChartAt STModel N.m
  have cut : ∀ᶠ y in 𝓝 x,C.symm (N.F (u y,y))∈range H.cut.inclusion := by
    have lo := (N.lo_smooth.continuousOn x X).continuousAt (N.Zo.mem_nhds X)
    have hi := (N.hi_smooth.continuousOn x X).continuousAt (N.Zo.mem_nhds X)
    filter_upwards [QO.eventually_mem XC,lo.eventually_lt uc L,uc.eventually_lt hi R] with y Y yL yR
    have Wf := N.native _ (j y Y)
    have E : C.symm (N.F (u y,y))=π (W.f (u y) (e.symm y)) := by
      rw [Wf.2.2.1]
      exact C.left_inv Wf.2.2.2.1
    rw [E]
    exact N.oldActive _ (read y Y).1 ((read y Y).2.1.symm ▸ yL) ((read y Y).2.2.symm ▸ yR)
  have K := N.native _ (j x XC)
  have Z : z∈C.target := by rw [show z=N.F (u x,x) from rfl,K.2.2.1]; exact C.map_source K.2.2.2.1
  obtain ⟨v,vD,vC⟩ := K.2.2.2.2
  have tD : HasDerivAt (fun t : ℝ=>(t,x)) (1,0) (u x) :=
    (hasDerivAt_id (u x)).prodMk (hasDerivAt_const (u x) x)
  have E := (K.2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (u x) tD
  have Jv : J (1,0)=v := E.unique vD
  have KC : ChartCausal G V' z (J (1,0)) := by
    rw [Jv]
    exact ⟨vC.1.le,vC.2⟩
  obtain ⟨s,conormal⟩ := H.actualS1_same_nonlinear_native_old_cut_height_has_its_true_smooth_positive_physical_conormal
    N.m N.F u x uc K.2.1 Z cut KC
  refine ⟨s,conormal,?_⟩
  have B : ChartCone G C.target V' :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction N.m Subset.rfl
  exact actualS1_the_true_future_weak_height_conormal_controls_its_own_physical_graph_kernel
    G C.target V' B z Z J (fderiv ℝ u x) (fun v Vv=>(conormal v Vv).le)

end
end EMClassification.Tod4
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_strict_interior_weak_height_owns_the_old_cut_smooth_jet_and_physical_conormal
