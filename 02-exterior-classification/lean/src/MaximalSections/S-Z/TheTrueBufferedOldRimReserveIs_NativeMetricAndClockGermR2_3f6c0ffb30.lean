import C30RTod5TheRadiallyCorrectedOriginalClockAndItsSameFixedRetainedPhysicalTensorPayTheEntireWeightedJetReserveBeforeAnyGraphR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_same_old_rim_partial_open
    (O:Set SpaceTimeModel)(Oo:IsOpen O)(f h:SpaceTimeModel→ℝ)(E:EqOn f h O)
    (v:SpaceTimeModel):
    EqOn (normActualOrdinaryPartial f v) (normActualOrdinaryPartial h v) O := by
  intro z hz
  have e:f=ᶠ[𝓝 z]h:=(Oo.eventually_mem hz).mono E
  exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L v) e.fderiv_eq

private theorem c30rTod5_same_old_rim_native_clock_partials
    (O:Set SpaceTimeModel)(Oo:IsOpen O)(f h:SpaceTimeModel→ℝ)(E:EqOn f h O)
    (i:Ix4):EqOn (fun z=>graphActualClockCovector f z i)
      (fun z=>graphActualClockCovector h z i) O :=
  c30rTod5_same_old_rim_partial_open O Oo f h E (eAxis i)

/-- Open-germ invariance of the exact full reserve used by the
weighted maximum argument. The derivatives are taken in the
unchanged physical receiving coordinates, not along the graph. -/
theorem c30rTod5_same_true_ambient_metric_and_comparison_clock_germs_keep_all_weighted_reserve_on_the_retained_open_room
    (G H:Cov2)(σ τ:SpaceTimeModel→ℝ)(O:Set SpaceTimeModel)(Oo:IsOpen O)
    (GS:EqOn G H O)(TS:EqOn σ τ O)(z:SpaceTimeModel)(hz:z∈O)
    (a b C L:ℝ)(old:C30RLead14OriginalWeightedReserve G σ z a b C L):
    C30RLead14OriginalWeightedReserve H τ z a b C L:=by
  have Q:=GS hz
  have c(i:Ix4):EqOn (fun y=>graphActualClockCovector σ y i) (fun y=>graphActualClockCovector τ y i) O:=
    c30rTod5_same_old_rim_native_clock_partials O Oo σ τ TS i
  have c₁(i j:Ix4):=c30rTod5_same_old_rim_partial_open O Oo _ _ (c i) (eAxis j)
  have c₂(i j k:Ix4):=c30rTod5_same_old_rim_partial_open O Oo _ _ (c₁ i j) (eAxis k)
  have g(i j:Ix4):EqOn (fun y=>G y i j) (fun y=>H y i j) O:=fun w hw=>congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) (GS hw)
  have g₁(i j k:Ix4):=c30rTod5_same_old_rim_partial_open O Oo _ _ (g i j) (eAxis k)
  have g₂(i j k l:Ix4):=c30rTod5_same_old_rim_partial_open O Oo _ _ (g₁ i j k) (eAxis l)
  have d(k:Ix4):graphMetricD G z (eAxis k)=graphMetricD H z (eAxis k):=by
    ext i j
    exact g₁ i j k hz
  have dd(k l:Ix4):graphMetricDD G z (eAxis k) (eAxis l)=graphMetricDD H z (eAxis k) (eAxis l):=by
    ext i j
    exact g₂ i j k l hz
  have q:graphActualClockCovector σ z=graphActualClockCovector τ z:=funext fun i=>c i hz
  have P:graphActualClockSquare G σ z=graphActualClockSquare H τ z:=by
    unfold graphActualClockSquare graphActualClockGradient
    rw [Q,q]
  refine ⟨old.a0,old.b0,old.C0,old.L0,P ▸ old.hL,Q ▸ old.gVal,Q ▸ old.invVal,?_,?_,?_,?_,?_⟩
  · intro i; rw [←d i]; exact old.gFirst i
  · intro i j; rw [←dd i j]; exact old.gSecond i j
  · intro i
    have e:graphActualClockCovector σ z i=graphActualClockCovector τ z i:=c i hz
    rw [←e]
    exact old.clockVal i
  · intro i j; rw [←c₁ i j hz]; exact old.clockFirst i j
  · intro i j k; rw [←c₂ i j k hz]; exact old.clockSecond i j k

private theorem c30rTod5_same_fixed_reserve_monotone
    (G:Cov2)(σ:SpaceTimeModel→ℝ)(z:SpaceTimeModel)
    (a b C L a' b' C' L':ℝ)
    (G₀:C30RLead14OriginalWeightedReserve G σ z a b C L)
    (A:a≤a')(B:b≤b')(U:C≤C')(P:0<L')(V:L'≤L):
    C30RLead14OriginalWeightedReserve G σ z a' b' C' L' := by
  refine ⟨G₀.a0.trans A,G₀.b0.trans B,G₀.C0.trans U,P,V.trans G₀.hL,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i j=>(G₀.gVal i j).trans A
  · exact fun i j=>(G₀.invVal i j).trans B
  · exact fun a i j=>(G₀.gFirst a i j).trans A
  · exact fun a b i j=>(G₀.gSecond a b i j).trans A
  · exact fun i=>(G₀.clockVal i).trans U
  · exact fun i j=>(G₀.clockFirst i j).trans U
  · exact fun i j k=>(G₀.clockSecond i j k).trans U

set_option maxHeartbeats 0 in
/-- One finite original receiving family, with arbitrary true open
buffers and compact test tubes, selects the four ambient constants
before any graph or late fill. Every later exact open native
registration gets the same constants at each true graph event. -/
theorem c30rTod5_the_fixed_finite_original_receiving_buffers_pay_one_weighted_ambient_reserve_for_every_same_native_rim_solver
    {J:Type*}[Fintype J]
    (G:J→Cov2)(σ:J→SpaceTimeModel→ℝ)(U K:J→Set SpaceTimeModel)
    (opens:∀j,IsOpen (U j))(comp:∀j,IsCompact (K j))(sub:∀j,K j⊆U j)
    (gS:∀j i k,ContDiffOn ℝ ∞ (fun z=>G j z i k) (U j))
    (tS:∀j,ContDiffOn ℝ ∞ (σ j) (U j))
    (det:∀j z,z∈U j→IsUnit (G j z).det)
    (temporal:∀j z,z∈U j→0<graphActualClockSquare (G j) (σ j) z):
    ∃a b C L:ℝ,0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      ∀j (H:Cov2)(τ:SpaceTimeModel→ℝ)(O:Set SpaceTimeModel),
       IsOpen O→EqOn (G j) H O→EqOn (σ j) τ O→
       ∀z∈K j∩O,C30RLead14OriginalWeightedReserve H τ z a b C L:=by
  classical
  have P(j:J):=c30rTod5_the_actual_radially_corrected_comparison_clock_on_one_fixed_retained_room_supplies_all_its_original_weighted_reserve
    (G j) (σ j) (U j) (K j) (opens j) (comp j) (sub j) (gS j) (tS j) (det j) (temporal j)
  choose a b C L ap bp Cp Lp pay using P
  let A:=∑j:J,a j
  let B:=∑j:J,b j
  let D:=∑j:J,C j
  let V:=1+(∑j:J,(L j)⁻¹)
  have VP:0<V:=add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _=>inv_nonneg.mpr (Lp j).le))
  have late(j:J):V⁻¹≤L j:=by
    have h:(L j)⁻¹≤V:=(Finset.single_le_sum (fun k _=>inv_nonneg.mpr (Lp k).le) (Finset.mem_univ j)).trans
      (by dsimp only [V];linarith)
    calc
      V⁻¹≤((L j)⁻¹)⁻¹:=by simpa only [one_div] using (one_div_le_one_div_of_le (inv_pos.mpr (Lp j)) h)
      _=L j:=inv_inv _
  refine ⟨A,B,D,V⁻¹,Finset.sum_nonneg (fun j _=>ap j),Finset.sum_nonneg (fun j _=>bp j),
    Finset.sum_nonneg (fun j _=>Cp j),inv_pos.mpr VP,?_⟩
  intro j H τ O Oo sameG sameT z hz
  have R:=c30rTod5_same_fixed_reserve_monotone (G j) (σ j) z _ _ _ _ A B D V⁻¹
    (pay j z hz.1) (Finset.single_le_sum (fun k _=>ap k) (Finset.mem_univ j))
    (Finset.single_le_sum (fun k _=>bp k) (Finset.mem_univ j))
    (Finset.single_le_sum (fun k _=>Cp k) (Finset.mem_univ j)) (inv_pos.mpr VP) (late j)
  exact c30rTod5_same_true_ambient_metric_and_comparison_clock_germs_keep_all_weighted_reserve_on_the_retained_open_room
    (G j) H (σ j) τ O Oo sameG sameT z hz.2 A B D V⁻¹ R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_finite_original_receiving_buffers_pay_one_weighted_ambient_reserve_for_every_same_native_rim_solver
