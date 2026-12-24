import C30RTod5ActualCompactClockReserveR2
import C30RTod5JointPhysicalADMAtlas
import C30RLead14NativeFiniteOldPriceR2
import C30RLead14CompactWeightedR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank
    {X I : Type*} [TopologicalSpace X] [Fintype I]
    (K O : Set X) (Kc : IsCompact K) (KO : K⊆O)
    (f : I→X→ℝ) (F : ∀ i,ContinuousOn (f i) O) :
    ∃ a : ℝ,0≤a ∧ ∀ i z,z∈K→|f i z|≤a := by
  classical
  by_cases N : K.Nonempty
  · have E (i : I) : ∃ a : ℝ,0≤a ∧ ∀ z∈K,|f i z|≤a := by
      obtain ⟨p,PK,H⟩ := Kc.exists_isMaxOn N ((F i).mono KO).abs
      exact ⟨|f i p|,abs_nonneg _,fun z Z=>H Z⟩
    choose b b0 hb using E
    refine ⟨∑ i : I,b i,Finset.sum_nonneg (fun i _=>b0 i),?_⟩
    intro i z Z
    exact (hb i z Z).trans (Finset.single_le_sum (fun j _=>b0 j) (Finset.mem_univ i))
  · exact ⟨0,le_rfl,fun _ z Z=>(N ⟨z,Z⟩).elim⟩


set_option autoImplicit false
set_option maxHeartbeats 0 in
/-- In a fixed genuinely retained receiving room, the weighted
estimate needs no jet of the maximal graph. The actual possibly
radially corrected clock has two covector derivatives; compactness
pays their price together with the original second metric jet. -/
theorem c30rTod5_the_actual_radially_corrected_comparison_clock_on_one_fixed_retained_room_supplies_all_its_original_weighted_reserve
    (G:Cov2)(σ:SpaceTimeModel→ℝ)(O K:Set SpaceTimeModel)(Oo:IsOpen O)(Kc:IsCompact K)(KO:K⊆O)
    (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)
    (sc:ContDiffOn ℝ ∞ σ O)(det:∀z∈O,IsUnit (G z).det)
    (clock:∀z∈O,0<graphActualClockSquare G σ z):
    ∃a b C L:ℝ,0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      ∀z∈K,C30RLead14OriginalWeightedReserve G σ z a b C L:=by
  have first(f:SpaceTimeModel→ℝ)(fs:ContDiffOn ℝ ∞ f O)(v:SpaceTimeModel):
      ContDiffOn ℝ ∞ (normActualOrdinaryPartial f v) O:=
    (fs.fderiv_of_isOpen Oo (m:=∞) (by simp)).clm_apply contDiffOn_const
  have gD(i j v:Ix4):ContDiffOn ℝ ∞ (fun z=>graphMetricD G z (eAxis v) i j) O:=
    first _ (sm i j) (eAxis v)
  have gDD(i j v w:Ix4):ContDiffOn ℝ ∞ (fun z=>graphMetricDD G z (eAxis v) (eAxis w) i j) O:=
    first _ (gD i j v) (eAxis w)
  let ξ:=graphActualClockCovector σ
  have q(i:Ix4):ContDiffOn ℝ ∞ (fun z=>ξ z i) O:=first σ sc (eAxis i)
  have dq(i j:Ix4):ContDiffOn ℝ ∞ (normActualOrdinaryPartial (fun z=>ξ z i) (eAxis j)) O:=
    first _ (q i) (eAxis j)
  have ddq(i j v:Ix4):ContDiffOn ℝ ∞ (normActualOrdinaryPartial
      (normActualOrdinaryPartial (fun z=>ξ z i) (eAxis j)) (eAxis v)) O:=
    first _ (dq i j) (eAxis v)
  have inv(i j:Ix4):ContinuousOn (fun z=>(G z)⁻¹ i j) O:=
    (actualMatrix_inverse_coefficient_contDiffOn O G sm (fun z Z=>(det z Z).ne_zero) i j).continuousOn
  have Qc:ContinuousOn (graphActualClockSquare G σ) O:=by
    change ContinuousOn (fun z=>-(∑i:Ix4,ξ z i * (∑j:Ix4,(G z)⁻¹ i j*ξ z j))) O
    have H (i:Ix4):ContinuousOn (fun z=>∑j:Ix4,(G z)⁻¹ i j*ξ z j) O:=
      continuousOn_finset_sum Finset.univ (fun j _=>(inv i j).mul (q j).continuousOn)
    have P:ContinuousOn (fun z=>∑i:Ix4,ξ z i*(∑j:Ix4,(G z)⁻¹ i j*ξ z j)) O:=
      continuousOn_finset_sum Finset.univ (fun i _=>(q i).continuousOn.mul (H i))
    exact P.neg
  obtain ⟨a₀,A₀,price₀⟩:=c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank K O Kc KO
      (fun ij:Ix4×Ix4=>fun z=>G z ij.1 ij.2) (fun ij=>(sm ij.1 ij.2).continuousOn)
  obtain ⟨a₁,A₁,price₁⟩:=c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank K O Kc KO
      (fun i:Ix4×Ix4×Ix4=>fun z=>graphMetricD G z (eAxis i.2.2) i.1 i.2.1)
      (fun i=>(gD i.1 i.2.1 i.2.2).continuousOn)
  obtain ⟨a₂,A₂,price₂⟩:=c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank K O Kc KO
      (fun i:Ix4×Ix4×Ix4×Ix4=>fun z=>graphMetricDD G z (eAxis i.2.2.1) (eAxis i.2.2.2) i.1 i.2.1)
      (fun i=>(gDD i.1 i.2.1 i.2.2.1 i.2.2.2).continuousOn)
  obtain ⟨b,B,priceB⟩:=c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank K O Kc KO
      (fun ij:Ix4×Ix4=>fun z=>(G z)⁻¹ ij.1 ij.2) (fun ij=>inv ij.1 ij.2)
  obtain ⟨c₀,C₀,clock₀⟩:=c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank K O Kc KO
      (fun i:Ix4=>fun z=>ξ z i) (fun i=>(q i).continuousOn)
  obtain ⟨c₁,C₁,clock₁⟩:=c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank K O Kc KO
      (fun ij:Ix4×Ix4=>normActualOrdinaryPartial (fun z=>ξ z ij.1) (eAxis ij.2))
      (fun ij=>(dq ij.1 ij.2).continuousOn)
  obtain ⟨c₂,C₂,clock₂⟩:=c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank K O Kc KO
      (fun ij:Ix4×Ix4×Ix4=>normActualOrdinaryPartial
        (normActualOrdinaryPartial (fun z=>ξ z ij.1) (eAxis ij.2.1)) (eAxis ij.2.2))
      (fun ij=>(ddq ij.1 ij.2.1 ij.2.2).continuousOn)
  have lower:∃L:ℝ,0<L ∧ ∀z∈K,L≤graphActualClockSquare G σ z:=by
    by_cases H:K.Nonempty
    · obtain ⟨x,X,atx⟩:=Kc.exists_isMinOn H (Qc.mono KO)
      exact ⟨_,clock x (KO X),fun z Z=>atx Z⟩
    · exact ⟨1,zero_lt_one,fun z Z=>(H ⟨z,Z⟩).elim⟩
  obtain ⟨L,Lp,pl⟩:=lower
  refine ⟨a₀+a₁+a₂,b,c₀+c₁+c₂,L,by positivity,B,by positivity,Lp,?_⟩
  intro z Z
  refine ⟨by positivity,B,by positivity,Lp,pl z Z,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i j=>(price₀ (i,j) z Z).trans (by linarith only [A₁,A₂])
  · exact fun i j=>priceB (i,j) z Z
  · exact fun v i j=>(price₁ (i,j,v) z Z).trans (by linarith only [A₀,A₂])
  · exact fun v w i j=>(price₂ (i,j,v,w) z Z).trans (by linarith only [A₀,A₁])
  · exact fun i=>(clock₀ i z Z).trans (by linarith only [C₁,C₂])
  · exact fun i v=>(clock₁ (i,v) z Z).trans (by linarith only [C₀,C₂])
  · exact fun i v w=>(clock₂ (i,v,w) z Z).trans (by linarith only [C₀,C₁])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_radially_corrected_comparison_clock_on_one_fixed_retained_room_supplies_all_its_original_weighted_reserve
