import TOD4_TOD5_GRAPH_ACTUAL_ONE_JOINT_PHYSICAL_METRIC_FAMILY_WRITES_THE_SAME_SMOOTH_TILTED_FLUX_AND_TRUE_HEIGHT_SOURCE_WITH_THEIR_JET_PARTIALS_R5
import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_GRADIENT_SYMBOL_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPACT_MATRIX_PRICE_R2
import Mathlib.Topology.Compactness.LocallyCompact

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.SpinClifford
  EMClassification.Tod3.SpinWeak EMClassification.Tod3.StationaryTransform
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

set_option maxHeartbeats 8400000 in
/-- The physical symbol in a genuine tilted room is symmetric
and positive throughout its full admissible jet room, not merely
on the graph. Shearing the very same Lorentz frame in the conormal
makes the graph block and its inverse positive. -/
theorem actualGraph_true_tilted_jet_slope_symbol_is_positive_from_the_same_lorentz_frame_and_pressure
    (G : Cov2) (x : SpaceModel) (t : ℝ) (p : SpaceModel)
    (f : ∀ i : Ix3,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i.succ) (x,t,p))
    (N : (G (actualGraphNativeFullJetEvent (x,t,p))).det<0)
    (S : (G (actualGraphNativeFullJetEvent (x,t,p))).transpose=G (actualGraphNativeFullJetEvent (x,t,p)))
    (Q : 0<actualGraphNativeFullJetPressure G (x,t,p))
    (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (LR : ∀ u v,actualFillingPair4 (G (actualGraphNativeFullJetEvent (x,t,p))) u v=graphMinkowskiPair (L u) (L v)) :
    let A (i j : Ix3) := fderiv ℝ (actualGraphVerticalFrozenJetFlux G i.succ)
      (x,t,p) (0,0,endUnitAxis j)
    (∀ i j,A i j=A j i)∧
    ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,A i j*v j*v i) := by
  intro A
  let y := actualAxisRepack.symm (t,x)
  let g := G y
  let C := actualFillingHeightShear (fun i=>p i)
  let K := actualFillingGraphShearedMetric g (fun i=>p i)
  let h := actualFillingAdaptedSpatialMetric K
  let P := stationaryGraphPressure G (fun _ i=>p i) y
  have ND : g.det<0 := N
  have SS : g.transpose=g := S
  have PP : 0<P := Q
  have sym : (g⁻¹).transpose=g⁻¹ := by rw [Matrix.transpose_nonsing_inv,SS]
  have gu := isUnit_iff_ne_zero.mpr ND.ne
  have KD : K.det=g.det := (actualFilling_graph_shear_pressure_no_rescale g (fun i=>p i) gu).1
  have ku : IsUnit K.det := KD.symm ▸ gu
  have sameP : -(K⁻¹ 0 0)=P := by
    rw [(actualFilling_actual_graph_shear_inverse_physical_slots g (fun i=>p i) gu sym).1]
    change -(g⁻¹ 0 0-2*(∑ i : Ix3,g⁻¹ 0 i.succ*p i)+
      (∑ i : Ix3,∑ j : Ix3,g⁻¹ i.succ j.succ*p i*p j))=
      0-g⁻¹ 0 0+2*(∑ i : Ix3,g⁻¹ 0 i.succ*p i)-
        (∑ i : Ix3,∑ j : Ix3,g⁻¹ i.succ j.succ*p i*p j)
    ring
  have hd : 0<h.det := by
    have H := actualFilling_adapted_spatial_det_same_pressure K ku
    change (actualFillingAdaptedSpatialMetric K).det=K⁻¹ 0 0*K.det at H
    change 0<(actualFillingAdaptedSpatialMetric K).det
    rw [H,KD]
    exact mul_pos_of_neg_of_neg (neg_pos.mp (sameP.symm ▸ PP)) ND
  obtain ⟨Ji,J₀,Jread⟩ :=
    actualFilling_adapted_height_frame_from_same_original_Lorentz g (fun i=>p i)
      (L : SpaceTimeModel→SpaceTimeModel) L.injective (map_zero L) LR
  have hpos : ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,h i j*v j*v i) :=
    actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal K ku (sameP.symm ▸ PP)
      _ Ji J₀ Jread
  have KS : K.transpose=K := by
    change (1 • (C.transpose*g*C)).transpose=1 • (C.transpose*g*C)
    rw [one_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,SS,Matrix.mul_assoc]
  have HS : h.transpose=h := by
    ext i j
    exact congrArg (fun X : R4=>X i.succ j.succ) KS
  obtain ⟨HH,hI⟩ := actualFilling_same_induced_inverse_symmetric_positive h
    (isUnit_iff_ne_zero.mpr hd.ne') HS hpos
  let b := Real.sqrt h.det*P⁻¹
  have b₀ : 0<b := mul_pos (Real.sqrt_pos.mpr hd) (inv_pos.mpr PP)
  have eq (i j : Ix3) : A i j=b*(h⁻¹) i j :=
    actualGraph_same_tilted_frozen_flux_gradient_symbol G x t p i j (f i) ND sym PP hd
  refine ⟨fun i j=>by rw [eq,eq,HH i j],?_⟩
  intro v V
  have same : (∑ i : Ix3,∑ j : Ix3,A i j*v j*v i)=b*(∑ i : Ix3,∑ j : Ix3,(h⁻¹) i j*v j*v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eq]
    ring
  rw [same]
  exact mul_pos b₀ (hI v V)

set_option maxHeartbeats 17000000 in
/-- The compact-chamber price for the actual tilted graphcompact
argument. The same parameter and physical chart are used for the
approximating graphs and the limit. Positive pressure and the original
pointwise Lorentz frames on an open room give one ellipticity constant
before any graph sequence or derivative bounds are chosen. -/
theorem actualGraph_the_true_lorentz_parameter_chamber_pays_one_buffered_uniform_ellipticity_for_its_own_tilted_graphs
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gN : ∀ z∈U,(G z.1 z.2).det<0)
    (gSym : ∀ z∈U,(G z.1 z.2).transpose=G z.1 z.2)
    (gLorentz : ∀ z∈U,∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (L a) (L b))
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ z∈O,0<actualGraphNativeFullJetPressure (G z.1) z.2)
    (P : Set ℝ) (Pc : IsCompact P) (K : Set ActualGraphFullJet) (Kc : IsCompact K)
    (KO : P×ˢK⊆O) (s : ℝ) (sP : s∈P) :
    let A (z : ActualGraphParameterJet) (i j : Ix3) :=
      fderiv ℝ (actualGraphVerticalFrozenJetFlux (G z.1) i.succ) z.2 (0,0,endUnitAxis j)
    ∃ (V : Opens ActualGraphFullJet) (ell : ℝ),0<ell∧K⊆V∧(∀ a∈V,(s,a)∈O)∧
      (∀ q∈P,∀ a∈K,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,(∑ j : Ix3,A (q,a) i j*v j)*v i)∧
      ∀ a∈V,(∀ i j,A (s,a) i j=A (s,a) j i)∧
        ∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,(∑ j : Ix3,A (s,a) i j*v j)*v i := by
  intro A
  obtain ⟨F,_,DF,_⟩ :=
    actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source G U O gS gN EV press
  obtain ⟨W,WC,WI,WO⟩ := exists_compact_between (Pc.prod Kc) O.isOpen KO
  have fA (i j : Ix3) : ContinuousOn (fun z=>A z i j) W :=
    (((DF i.succ).clm_apply (contDiffOn_const (c:=((0,0,endUnitAxis j):ActualGraphFullJet)))).continuousOn).mono WO
  have pos (z : ActualGraphParameterJet) (Z : z∈O) :
      (∀ i j,A z i j=A z j i) ∧
      ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,A z i j*v j*v i) := by
    have included : ContDiffAt ℝ ∞ (fun u : ActualGraphFullJet=>(z.1,u)) z.2 :=
      contDiffAt_const.prodMk contDiffAt_id
    have f (i : Ix3) : DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux (G z.1) i.succ) z.2 := by
      have fs : ContDiffAt ℝ ∞ (fun q : ActualGraphParameterJet=>
          actualGraphVerticalFrozenJetFlux (G q.1) i.succ q.2) (z.1,z.2) :=
        (F i.succ).contDiffAt (O.isOpen.mem_nhds Z)
      have e := (fs.comp z.2 included).differentiableAt (by simp)
      exact e
    obtain ⟨J,Jr⟩ := gLorentz (actualGraphNativeFullJetParameterEvent z) (EV Z)
    exact actualGraph_true_tilted_jet_slope_symbol_is_positive_from_the_same_lorentz_frame_and_pressure
      (G z.1) z.2.1 z.2.2.1 z.2.2.2 f (gN _ (EV Z)) (gSym _ (EV Z)) (press z Z) J Jr
  obtain ⟨ell,ell₀,_,_,_,lower⟩ := actualFilling_same_compact_buffer_uniform_ellipticity W WC A fA
    (fun z Z=>(pos z (WO Z)).2)
  let V : Opens ActualGraphFullJet := ⟨(fun a=>(s,a))⁻¹' interior W,
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)⟩
  have read (v : SpaceModel) (z : ActualGraphParameterJet) :
      (∑ i : Ix3,(∑ j : Ix3,A z i j*v j)*v i)=(∑ i : Ix3,∑ j : Ix3,A z i j*v j*v i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  refine ⟨V,ell,ell₀,fun a Y=>WI ⟨sP,Y⟩,fun a Y=>WO (interior_subset Y),?_,?_⟩
  · intro q Q a Y v
    rw [read]
    exact lower (q,a) (interior_subset (WI ⟨Q,Y⟩)) v
  · intro a Y
    have h : (s,a)∈W := interior_subset Y
    refine ⟨(pos (s,a) (WO h)).1,fun v=>?_⟩
    rw [read]
    exact lower (s,a) h v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_true_tilted_jet_slope_symbol_is_positive_from_the_same_lorentz_frame_and_pressure
#print axioms EMClassification.Tod4.actualGraph_the_true_lorentz_parameter_chamber_pays_one_buffered_uniform_ellipticity_for_its_own_tilted_graphs
