import C30RTod5GenuineFiniteTiltsR6
import C30RTod5BadRoomFromActualGraphsR3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_centered_true_bad_root_keeps_the_original_labeled_event
    (v q : SpaceModel) (b : ℝ) :
    c30rLead14FixedTiltRead v 0 (b,q-b • v)=(q,b) := by
  apply Prod.ext
  · change 0+((q-b • v)+b • v)=q
    simp
  · change (0:ℝ)+b=b
    simp

attribute [local irreducible] chartB stationaryGraphNormalCoord
  actualGraphNativeFullJetPressure actualGraphImmersionMaximalGauge

set_option maxHeartbeats 0 in
/-- Produce the genuine fixed-chart finite regraphs at a bad-lapse
cluster from its own original finite graph functions and their
physical NORMAL bounds. The old stationary slopes and the old
positive lapse floor are NOT inputs. The new verticals genuinely
tilt into the physical cone and the graph event and its signed
original Killing lapse are tracked in the same stationary labels.
The old metric's clock is centered at the bad limiting height h. -/
theorem c30rTod5_the_actual_finite_original_graphs_produce_their_own_tilted_bad_lapse_room
    (u L : ℕ→SpaceModel→ℝ) (i : ℕ→ℕ) (q : ℕ→SpaceModel) (h : ℝ)
    (qL : Tendsto q atTop (𝓝 (0:SpaceModel)))
    (hL : Tendsto (fun n=>u (i n) (q n)) atTop (𝓝 h))
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (gs : ∀ a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 a b) U)
    (gd : ∀ z∈U,(G z.1 z.2).det<0) (sym : ∀ s z,(G s z).transpose=G s z)
    (lor : ∀ z∈U,∃ R : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (R a) (R b))
    (t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s)) (xU : (s,0)∈U)
    (v : SpaceModel)
    (time : ∀ z∈U,chartB (G z.1) z.2 (actualAxisRepack.symm (1,v))
      (actualAxisRepack.symm (1,v))<0)
    (stat : ∃ A : SpaceModel→Matrix Ix4 Ix4 ℝ,
      ∀ z∈(fun z=>(s,z)) ⁻¹' U,G s z=A (actualAxisRepack z).2)
    (O : Set SpaceModel) (Oo : IsOpen O) (O0 : (0:SpaceModel)∈O)
    (A M δ : ℝ) (A0 : 0≤A) (M0 : 0≤M) (δ0 : 0<δ)
    (finite : ∀ᶠ n in atTop,∀ y∈O,
      let w := fun z=>u (i n) z-h
      let x := actualGraphTiltedRepackImmersion w y
      let p := actualGraphVerticalPhysicalSlope w
      let N := stationaryGraphNormalCoord (G (t n)) p
      ContDiffAt ℝ ∞ w y ∧
      C30RLead14OneActualOldGraphNormalPrice (G (t n)) w v y A M δ ∧
      (t n,x)∈U ∧ actualGraphImmersionMaximalGauge (G (t n)) (actualGraphTiltedRepackImmersion w) (N∘actualGraphTiltedRepackImmersion w) y=0 ∧
      L (i n) y=-chartB (G (t n)) x (N x) (eAxis 0)) :
    ∃ sel : ℕ→ℕ,Tendsto sel atTop atTop ∧
      Nonempty (C30RLead14PhysicalBadRoom u L (i∘sel) (q∘sel) (0:SpaceModel) h) := by
  obtain ⟨N,fin⟩ := eventually_atTop.mp finite
  let sel : ℕ→ℕ := fun n=>N+n
  have selL : Tendsto sel atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_add_left _ _) tendsto_id
  let w₀ : ℕ→SpaceModel→ℝ := fun n z=>u ((i∘sel) n) z-h
  let t₀ : ℕ→ℝ := t∘sel
  let b (n : ℕ) := w₀ n (q (sel n))
  let a (n : ℕ) := q (sel n)-b n • v
  have BL : Tendsto b atTop (𝓝 0) := by
    change Tendsto (fun n=>u (i (sel n)) (q (sel n))-h) atTop (𝓝 0)
    have H : Tendsto (fun n=>u (i (sel n)) (q (sel n))) atTop (𝓝 h) := hL.comp selL
    simpa only [sub_self] using H.sub (tendsto_const_nhds (x:=h))
  have AL : Tendsto a atTop (𝓝 0) := by
    change Tendsto (fun n=>q (sel n)-b n • v) atTop (𝓝 0)
    have Q : Tendsto (fun n=>q (sel n)) atTop (𝓝 (0:SpaceModel)) := qL.comp selL
    simpa only [zero_smul,sub_zero] using Q.sub (BL.smul (tendsto_const_nhds (x:=v)))
  have root (n : ℕ) : c30rLead14FixedTiltRead v 0 (b n,a n)=(q (sel n),b n) :=
    c30rTod5_centered_true_bad_root_keeps_the_original_labeled_event v _ _
  have reach (n : ℕ) : ∀ y∈O,
      let x := actualGraphTiltedRepackImmersion (w₀ n) y
      let p := actualGraphVerticalPhysicalSlope (w₀ n)
      let N := stationaryGraphNormalCoord (G (t₀ n)) p
      ContDiffAt ℝ ∞ (w₀ n) y ∧ C30RLead14OneActualOldGraphNormalPrice (G (t₀ n)) (w₀ n) v y A M δ ∧
      (t₀ n,x)∈U ∧ actualGraphImmersionMaximalGauge (G (t₀ n)) (actualGraphTiltedRepackImmersion (w₀ n))
        (N∘actualGraphTiltedRepackImmersion (w₀ n)) y=0 ∧
      L ((i∘sel) n) y= -chartB (G (t₀ n)) x (N x) (eAxis 0) :=
    fin (sel n) (Nat.le_add_right _ _)
  let W := actualAxisRepack.symm (1,v)
  let B := ∑ j : Ix4,|W j|
  have B0 : 0≤B := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have WB : actualGraphWrittenCoordinateBound B W :=
    fun j=>Finset.single_le_sum (fun k _=>abs_nonneg (W k)) (Finset.mem_univ j)
  let f := Prod.fst∘c30rLead14FixedTiltRead v 0
  have fC : Continuous f := continuous_fst.comp (continuous_const.add (c30rLead14FixedTiltReadLinear v).continuous)
  have f0 : f (0,0)=0 := by
    change (0:SpaceModel)+(0+(0:ℝ) • v)=0
    simp
  have inside0 : f ((0:ℝ),(0:SpaceModel))∈O := f0.symm ▸ O0
  obtain ⟨r,r0,inside⟩ := Metric.mem_nhds_iff.mp ((Oo.preimage fC).mem_nhds inside0)
  have box : MapsTo f (Icc (-(r/2)) (r/2)×ˢball (0:SpaceModel) (r/2)) O := by
    intro z Z
    apply inside
    apply mem_ball.mpr
    have h₁ : dist z.1 (0:ℝ)<r := by
      rw [Real.dist_eq,sub_zero]
      exact (abs_le.mpr ⟨by linarith only [Z.1.1],Z.1.2⟩).trans_lt (half_lt_self r0)
    have h₂ := (mem_ball.mp Z.2).trans (half_lt_self r0)
    simpa only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff] using And.intro h₁ h₂
  obtain ⟨w,ell,ρ,m,ρ0,m0,geom⟩ :=
    c30rLead14_true_finite_original_graphs_produce_their_common_maximal_tilted_sequences
      G U Uo gs gd sym lor v time t₀ w₀ O a b (r/2) (r/2) A M B δ
      (half_pos r0) (half_pos r0) A0 M0 B0 δ0 AL BL
      (fun n y Y=>(reach n y Y).1) box
      (Eventually.of_forall (fun n=>by rw [root])) WB
      (Eventually.of_forall (fun n y Y=>⟨(reach n y Y).2.1,(reach n y Y).2.2.1,(reach n y Y).2.2.2.1⟩))
  let P : SpaceTimeModel≃L[ℝ]SpaceTimeModel := c30rLead14TiltWritten v
  let V : Set (ℝ×SpaceTimeModel) := c30rLead14JointTiltEvent 0 P ⁻¹' U
  let H : ℝ→Cov2 := fun t=>nullFluxBoxMetric (G t) 0 P
  obtain ⟨Vo,vs,vd,vsym,vl,vt⟩ :=
    c30rLead14_real_affine_pullback_family_keeps_its_exact_lorentz_room G U Uo gs gd sym lor v 0 time
  have V0 : (s,actualAxisRepack.symm (0,0))∈V := by
    change (s,0+P (actualAxisRepack.symm (0,0)))∈U
    have Z : actualAxisRepack.symm ((0:ℝ),(0:SpaceModel))=0 := map_zero _
    rwa [Z,map_zero,zero_add]
  obtain ⟨F,FS⟩ := stat
  have Hstat : ∃ F' : SpaceModel→Matrix Ix4 Ix4 ℝ,
      ∀ y∈(fun z=>(s,z)) ⁻¹' V,H s y=F' (actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack y)) := by
    obtain ⟨B,E⟩ := c30rLead14_tilted_stationarity_is_read_in_the_original_labels (G s) v
      ((fun z : SpaceTimeModel=>(s,z)) ⁻¹' U) F FS
    refine ⟨B,?_⟩
    intro y Y
    apply E
    change (s,0+P y)∈U at Y
    change (s,P y)∈U
    rwa [zero_add] at Y
  refine ⟨sel,selL,?_⟩
  apply c30rLead14_classical_maximal_regraphs_pay_their_own_physical_bad_room
    u L (i∘sel) (q∘sel) 0 h v id continuous_id rfl H V Vo vs vd vsym vl vt t₀ s (ts.comp selL)
    V0 Hstat w ell ρ m ρ0 m0 a b AL BL
  · filter_upwards [geom] with n N
    refine ⟨N.1,N.2.1,N.2.2.1,?_⟩
    intro y Y
    obtain ⟨hV,hP,hM,zO,hOld,hLap⟩ := N.2.2.2 y Y
    let z := c30rLead14TrueTiltSpaceProjection v (w n) y
    have same : (c30rLead14ReadTiltedRoom v id h (w n y,y)).1=z := rfl
    have reads : (c30rLead14ReadTiltedRoom v id h (w n y,y)).2=u ((i∘sel) n) z := by
      change h+w n y=u ((i∘sel) n) z
      calc
        h+w n y = h+w₀ n z := congrArg (fun b : ℝ=>h+b) hOld
        _ = u ((i∘sel) n) z := by
          change h+(u ((i∘sel) n) z-h)=u ((i∘sel) n) z
          ring
    refine ⟨hV,hP,hM,?_,?_⟩
    · rw [same]
      exact reads
    · rw [same,hLap]
      exact (reach n z zO).2.2.2.2
  · filter_upwards [geom] with n N
    change actualGraphAffineTiltedOldSpatialRead v (w n (a n),a n)=q (sel n)
    rw [N.2.2.1]
    change a n+b n • v=q (sel n)
    dsimp only [a]
    exact sub_add_cancel _ _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_finite_original_graphs_produce_their_own_tilted_bad_lapse_room
