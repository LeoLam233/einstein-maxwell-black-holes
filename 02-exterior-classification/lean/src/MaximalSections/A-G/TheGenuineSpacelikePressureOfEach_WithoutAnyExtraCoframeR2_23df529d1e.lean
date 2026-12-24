import C30RTod5TheSamePhysicalStationarySymbolSuppliesItsOwnPositiveCoframeToTheOriginalBarrierComparisonR3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2

namespace EMClassification.Tod4
open Matrix Set Filter Function
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false
local notation "Slope" => SpaceModel→L[ℝ]ℝ

set_option maxHeartbeats 0 in
/-- Every strictly spacelike graph, including the genuine signed
matching barriers, produces its own strict principal matrix from its
physical Lorentz frame. This does not assume the spatial part of the
ambient inverse, which need not be positive in a rotating end. -/
theorem c30rTod5_the_actual_stationary_contact_symbol_is_strictly_positive_from_only_the_same_lorentz_metric_and_graph_pressure
    (G:Cov2)(x:SpaceTimeModel)(p:Slope)
    (N:(G x).det<0)(S:(G x).transpose=G x)
    (P:0<stationaryGraphPressure G (fun _ j=>p (endUnitAxis j)) x)
    (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (LR:∀u v,actualFillingPair4 (G x) u v=graphMinkowskiPair (L u) (L v)):
    ∀ v:Tangent,v≠0→0<spinPhysicalQuadratic (c30rTod5ActualPositiveStationarySymbol G x p) v:=by
  let g:=G x
  let a:Ix3→ℝ:=fun i=>p (endUnitAxis i)
  let C:=actualFillingHeightShear a
  let K:=actualFillingGraphShearedMetric g a
  let h:=actualFillingAdaptedSpatialMetric K
  let B:=stationaryGraphPressure G (fun _=>a) x
  have gp:g.det<0:=N
  have gu:IsUnit g.det:=isUnit_iff_ne_zero.mpr gp.ne
  have GS:g.transpose=g:=S
  have gi:(g⁻¹).transpose=g⁻¹:=by rw [Matrix.transpose_nonsing_inv,GS]
  have BP:0<B:=P
  have dK:K.det=g.det:=(actualFilling_graph_shear_pressure_no_rescale g a gu).1
  have ku:IsUnit K.det:=dK.symm ▸ gu
  obtain ⟨view₀,view₁,view₂⟩:=actualFilling_actual_graph_shear_inverse_physical_slots g a gu gi
  have pK:K⁻¹ 0 0= -B:=by
    change (actualFillingGraphShearedMetric g a)⁻¹ 0 0=_
    rw [view₀]
    change (g⁻¹) 0 0-2*(∑ j:Ix3,g⁻¹ 0 j.succ*a j)+
      (∑ i:Ix3,∑ j:Ix3,g⁻¹ i.succ j.succ*a i*a j)=
      -(0-(g⁻¹) 0 0+2*(∑ j:Ix3,g⁻¹ 0 j.succ*a j)-
        (∑ i:Ix3,∑ j:Ix3,g⁻¹ i.succ j.succ*a i*a j))
    ring
  have kp:0< -(K⁻¹ 0 0):=by simpa only [pK,neg_neg] using BP
  have hd:0<h.det:=by
    change 0<(actualFillingAdaptedSpatialMetric K).det
    rw [actualFilling_adapted_spatial_det_same_pressure K ku,dK,pK]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos BP) gp
  obtain ⟨Ji,J₀,Jread⟩:=actualFilling_adapted_height_frame_from_same_original_Lorentz g a
    L L.injective (map_zero L) LR
  have hpos:=actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal K ku kp _ Ji J₀ Jread
  have KS:K.transpose=K:=by
    change (1 • (C.transpose*g*C)).transpose=1 • (C.transpose*g*C)
    rw [one_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,GS,Matrix.mul_assoc]
  have HS:h.transpose=h:=by
    ext i j
    exact congrArg (fun X : R4=>X i.succ j.succ) KS
  have hI:∀v:SpaceModel,v≠0→0<(∑ i:Ix3,∑ j:Ix3,h⁻¹ i j*v j*v i):=
    (actualFilling_same_induced_inverse_symmetric_positive h (isUnit_iff_ne_zero.mpr hd.ne') HS hpos).2
  let c:=Real.sqrt (-g.det)/Real.sqrt B
  have cp:0<c:=div_pos (Real.sqrt_pos.2 (neg_pos.mpr gp)) (Real.sqrt_pos.2 BP)
  let V:=c30rTod5ActualPositiveStationarySymbol G x p
  have eq(i j:Ix3):V i j=c*(h⁻¹) i j:=by
    have inv := actualFilling_adapted_spatial_symbol_is_induced_inverse K ku
      (by rw [pK];exact neg_ne_zero.mpr BP.ne')
    have iv:=congrArg (fun X:Matrix Ix3 Ix3 ℝ=>X i j) inv
    change K⁻¹ i.succ j.succ-K⁻¹ i.succ 0*K⁻¹ 0 j.succ/(K⁻¹ 0 0)=(h⁻¹) i j at iv
    have ks:(K⁻¹).transpose=K⁻¹:=by rw [Matrix.transpose_nonsing_inv,KS]
    have s:(K⁻¹) 0 j.succ=(K⁻¹) j.succ 0:=(congrArg (fun X:R4=>X 0 j.succ) ks).symm
    rw [s] at iv
    change K⁻¹ i.succ j.succ-K⁻¹ i.succ 0*K⁻¹ j.succ 0/(K⁻¹ 0 0)=_ at iv
    rw [show K⁻¹ i.succ j.succ=g⁻¹ i.succ j.succ from view₂ i j,
      show K⁻¹ i.succ 0=g⁻¹ i.succ 0-∑ l:Ix3,g⁻¹ i.succ l.succ*a l from view₁ i,
      show K⁻¹ j.succ 0=g⁻¹ j.succ 0-∑ l:Ix3,g⁻¹ j.succ l.succ*a l from view₁ j,pK] at iv
    unfold V c30rTod5ActualPositiveStationarySymbol
    change c*(g⁻¹ i.succ j.succ+
      ((∑ l:Ix3,g⁻¹ i.succ l.succ*a l)-g⁻¹ i.succ 0)*
      ((∑ l:Ix3,g⁻¹ j.succ l.succ*a l)-g⁻¹ j.succ 0)/B)=_
    congr 1
    rw [←iv]
    ring
  intro v V₀
  let w:SpaceModel:=WithLp.toLp 2 v
  have w₀:w≠0:=by
    intro h
    apply V₀
    exact funext (fun i=>congrArg (fun z:SpaceModel=>z i) h)
  have E:spinPhysicalQuadratic V v=c*(∑i:Ix3,∑j:Ix3,h⁻¹ i j*w j*w i):=by
    unfold spinPhysicalQuadratic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eq]
    change c*(h⁻¹) i j*v i*v j=c*((h⁻¹) i j*v j*v i)
    ring
  exact E.symm ▸ mul_pos cp (hI w w₀)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_stationary_contact_symbol_is_strictly_positive_from_only_the_same_lorentz_metric_and_graph_pressure
