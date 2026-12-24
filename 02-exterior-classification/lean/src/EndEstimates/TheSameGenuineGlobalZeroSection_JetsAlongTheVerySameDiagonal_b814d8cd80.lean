import C30RTod5TheSameSharpComparisonRoomsActuallyGiveEveryOriginalMovingMaximalGermR3
import C30RTod5TheSameMovingSharpJetPaysTheActualFinalHorizontalLapseR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- If a cofinal reindexing repeats or goes backwards, it still contains
a strictly increasing list of its values. This does not discard or
rechoose the diagonal in the final convergence assertion. -/
private theorem strictOriginalSubcut6 (j:ℕ→ℕ) (hj:Tendsto j atTop atTop):
    ∃ f:ℕ→ℕ,StrictMono (j∘f):=by
  classical
  have later(k:ℕ):∃i:ℕ,j k<j i:=by
    obtain ⟨N,hN⟩:=eventually_atTop.mp (hj.eventually (eventually_ge_atTop (j k+1)))
    exact ⟨N,(Nat.lt_succ_self _).trans_le (hN N le_rfl)⟩
  choose step advance using later
  let f:ℕ→ℕ:=Nat.rec (0:ℕ) (fun _ k=>step k)
  exact ⟨f,strictMono_nat_of_lt_succ (fun n=>advance (f n))⟩

private theorem sameMovingHeightAtPhysicalPoints6 {X:Type*} [TopologicalSpace X]
    (u:ℕ→X→ℝ)(d:ℕ→ℕ)(dm:StrictMono d)(w:X→ℝ)
    (value:∀p,Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)))
    (close:∀p (ε:ℝ),0<ε→∃N:ℕ,∀ᶠ q in 𝓝 p,∀n≥N,dist (u n q) (u n p)<ε)
    (p:X)(k:ℕ→ℕ)(a:ℕ→X)(kL:Tendsto k atTop atTop)(aL:Tendsto a atTop (𝓝 p)):
    Tendsto (fun n=>u (d (k n)) (a n)) atTop (𝓝 (w p)):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨N,near⟩:=close p (ε/2) (half_pos ep)
  have ctr:Tendsto (fun n=>u (d (k n)) p) atTop (𝓝 (w p)):=(value p).comp kL
  filter_upwards [aL.eventually near,(dm.tendsto_atTop.comp kL).eventually (eventually_ge_atTop N),
    Metric.tendsto_nhds.mp ctr (ε/2) (half_pos ep)] with n atPoint enough atCenter
  have hp : dist (u (d (k n)) (a n)) (u (d (k n)) p) < ε/2 :=
    atPoint (d (k n)) enough
  calc
    dist (u (d (k n)) (a n)) (w p) ≤ dist (u (d (k n)) (a n)) (u (d (k n)) p) + dist (u (d (k n)) p) (w p) := dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add hp atCenter
    _ = ε := by ring

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

local instance : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

/-- A fixed physical height diagonal has a unique full first jet at each
genuine original point. Every returned smooth native germ agrees on an
open set with that very SAME global height, by moving-value convergence.
Consequently the FULL selected diagonal converges in first jets at every
marked point, not merely some further point-dependent subsequence. -/
theorem c30rTod6_the_actual_cofinal_global_height_and_all_its_original_centered_first_jets_converge_along_one_and_the_same_diagonal
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (s:ℝ)(u:ℕ→C30RBase H→ℝ)(d:ℕ→ℕ)(dm:StrictMono d)(w:C30RBase H→ℝ)
    (value:∀p,Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)))
    (close:∀p (ε:ℝ),0<ε→∃N:ℕ,∀ᶠ q in 𝓝 p,∀n≥N,dist (u n q) (u n p)<ε)
    (rooms:∀p (b:ℕ→ℕ),StrictMono b→Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q s u b p)):
    ∀p:C30RBase H,Tendsto
      (fun n=>actualGraphFullJetDisplay (c30rNativeHeight H (u (d n)) p) (c30rModelCenter H p))
      atTop (𝓝 (actualGraphFullJetDisplay (c30rNativeHeight H w p) (c30rModelCenter H p))):=by
  classical
  intro p
  let ep:=extChartAt CutModel p
  let x:=c30rModelCenter H p
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨cut,ci⟩:=strictOriginalSubcut6 j hj
  let k:ℕ→ℕ:=j∘cut
  have ki:StrictMono k:=ci
  obtain ⟨W⟩:=rooms p (d∘k) (dm.comp ki)
  let v:SpaceModel→ℝ:=W.native.w
  have vread:v=W.native.w:=rfl
  clear_value v
  have reads(y:SpaceModel)(hy:y∈W.native.V):c30rNativeHeight H w p y=v y:=by
    obtain ⟨i,a,iL,aL,orig⟩:=W.native.read y hy
    have same:Tendsto (fun n=>u (d (k (i n))) (a n)) atTop (𝓝 (w (ep.symm y))):=
      sameMovingHeightAtPhysicalPoints6 u d dm w value close (ep.symm y) (k∘i) a (ki.tendsto_atTop.comp iL) aL
    have eq:w (ep.symm y)=v y:=by
      rw [vread]
      exact tendsto_nhds_unique same orig
    simpa only [c30rNativeHeight,Function.comp_apply,ep] using eq
  have fixed:c30rNativeHeight H w p=ᶠ[𝓝 x] v:=(W.native.openV.eventually_mem W.native.point).mono reads
  have jets:actualGraphFullJetDisplay (c30rNativeHeight H w p) x=actualGraphFullJetDisplay v x:=by
    unfold actualGraphFullJetDisplay
    rw [fixed.self_of_nhds,fixed.fderiv_eq]
  refine ⟨cut∘W.select,?_⟩
  change Tendsto (fun n=>actualGraphFullJetDisplay (c30rNativeHeight H (u ((d∘k) (W.select n))) p) x)
    atTop (𝓝 (actualGraphFullJetDisplay (c30rNativeHeight H w p) x))
  rw [jets,vread]
  exact W.centerJet

/-- The physical BASE lapse (not the lapse divided by L, nor one
multiplied by sqrt(1-s²)) is read by the true conformal ratio and the
genuine pressure. It is continuous at the actual positive-pressure zero
parameter graph of the original, retained orbit chart. -/
theorem c30rTod6_the_actual_unscaled_base_lapse_converges_on_the_same_physical_first_jet_diagonal_at_parameter_zero
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(s:ℕ→ℝ)(J:ℕ→ActualGraphFullJet)(J₀:ActualGraphFullJet)
    (sl:Tendsto s atTop (𝓝 0))(jl:Tendsto J atTop (𝓝 J₀))
    (room:(0,actualGraphNativeFullJetEvent J₀)∈c30rTod5ActualOpenRawSharpRoom D Q p)
    (pos:0<actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p 0) J₀):
    let read:ℝ→ActualGraphFullJet→ℝ:=fun a j=>
      (c30rSourceL D Q p a (actualGraphNativeFullJetEvent j))^(1/3:ℝ)/
        Real.sqrt (actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p a) j)
    Tendsto (fun n=>read (s n) (J n)) atTop (𝓝 (read 0 J₀)):=by
  intro read
  let U:Set (ℝ×SpaceTimeModel):=c30rTod5ActualOpenRawSharpRoom D Q p
  let G:ℝ→Cov2:=fun a=>c30rGSharpFromOriginal D Q p a
  let E:(ℝ×ActualGraphFullJet)→(ℝ×SpaceTimeModel):=actualGraphJointPressureEvent
  let L:(ℝ×SpaceTimeModel)→ℝ:=fun z=>c30rSourceL D Q p z.1 z.2
  let P:(ℝ×ActualGraphFullJet)→ℝ:=actualGraphJointParameterPressure G
  let W:ℕ→ℝ×ActualGraphFullJet:=fun n=>(s n,J n)
  let q:ℝ×ActualGraphFullJet:=(0,J₀)
  have eu:E q∈U:=room
  have Ec:Continuous E:=continuous_fst.prodMk
    (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.continuous.comp continuous_snd)
  have wl:Tendsto W atTop (𝓝 q):=sl.prodMk_nhds jl
  have el:Tendsto (E∘W) atTop (𝓝 (E q)):=Ec.continuousAt.tendsto.comp wl
  obtain ⟨Uo,gS,lor⟩:=c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q p
  have det(z:ℝ×SpaceTimeModel)(hz:z∈U):(G z.1 z.2).det<0:=(lor z hz).1
  obtain ⟨LS,posL⟩:=c30rTod5_the_same_original_sharp_open_room_carries_its_jointly_smooth_true_positive_L D Q p
  have ll:Tendsto (L∘E∘W) atTop (𝓝 (L (E q))):=(LS.contDiffAt (Uo.mem_nhds eu)).continuousAt.tendsto.comp el
  have pl:Tendsto (P∘W) atTop (𝓝 (P q)):=by
    have cp:ContinuousOn P (E ⁻¹' U):=
      c30rLead14_real_joint_graph_pressure_is_continuous_on_its_unchanged_chart G U gS det
    exact (cp.continuousAt ((Uo.preimage Ec).mem_nhds eu)).tendsto.comp wl
  have lp:0<L (E q):=posL (E q) eu
  have pp:0<P q:=pos
  have pw:ContinuousAt (fun a:ℝ=>a^(1/3:ℝ)) (L (E q)):=
    Real.continuousAt_rpow_const (L (E q)) (1/3:ℝ) (Or.inl lp.ne')
  exact (pw.tendsto.comp ll).div (Real.continuous_sqrt.continuousAt.tendsto.comp pl) (Real.sqrt_pos.2 pp).ne'

/-- Choose a single bound BEFORE the marked point. Its eventual cutoff
may depend on that point; closedness and the same global diagonal put
the full marked surface under the same bound for the true zero-parameter
uncut graph. No compact-uniform convergence of the jets is asserted. -/
theorem c30rTod6_the_same_zero_parameter_section_inherits_the_unscaled_true_lapse_price_simultaneously_at_every_mark_of_each_fixed_physical_cut
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (u:ℕ→C30RBase H→ℝ)(s:ℕ→ℝ)(sl:Tendsto s atTop (𝓝 0))
    (d:ℕ→ℕ)(dm:StrictMono d)(w:C30RBase H→ℝ)
    (value:∀p,Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)))
    (close:∀p (ε:ℝ),0<ε→∃N:ℕ,∀ᶠ q in 𝓝 p,∀n≥N,dist (u n q) (u n p)<ε)
    (rooms:∀p (b:ℕ→ℕ),StrictMono b→Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q 0 u b p))
    (K:Set (C30RBase H))(η:ℝ):
    let jet:=fun (f:C30RBase H→ℝ) (p:C30RBase H)=>actualGraphFullJetDisplay (c30rNativeHeight H f p) (c30rModelCenter H p)
    let read:=fun (p:C30RBase H) (a:ℝ) (J:ActualGraphFullJet)=>
      (c30rSourceL D Q p a (actualGraphNativeFullJetEvent J))^(1/3:ℝ)/
        Real.sqrt (actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p a) J)
    (∀p∈K,(0,actualGraphNativeFullJetEvent (jet w p))∈c30rTod5ActualOpenRawSharpRoom D Q p ∧
        0<actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p 0) (jet w p))→
    (∀p∈K,∀ᶠ n in atTop,read p (s n) (jet (u n) p)≤η)→
    ∀p∈K,Tendsto (fun n=>read p (s (d n)) (jet (u (d n)) p)) atTop (𝓝 (read p 0 (jet w p))) ∧
      read p 0 (jet w p)≤η:=by
  intro jet read finalPrice earlyPrice p hp
  have one:=c30rTod6_the_actual_cofinal_global_height_and_all_its_original_centered_first_jets_converge_along_one_and_the_same_diagonal
    D Q 0 u d dm w value close rooms p
  have lim:Tendsto (fun n=>read p (s (d n)) (jet (u (d n)) p)) atTop (𝓝 (read p 0 (jet w p))):=
    c30rTod6_the_actual_unscaled_base_lapse_converges_on_the_same_physical_first_jet_diagonal_at_parameter_zero D Q p
      (s∘d) (fun n=>jet (u (d n)) p) (jet w p) (sl.comp dm.tendsto_atTop) one (finalPrice p hp).1 (finalPrice p hp).2
  exact ⟨lim,le_of_tendsto lim (dm.tendsto_atTop.eventually (earlyPrice p hp))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_cofinal_global_height_and_all_its_original_centered_first_jets_converge_along_one_and_the_same_diagonal
#print axioms EMClassification.Tod4.c30rTod6_the_actual_unscaled_base_lapse_converges_on_the_same_physical_first_jet_diagonal_at_parameter_zero
#print axioms EMClassification.Tod4.c30rTod6_the_same_zero_parameter_section_inherits_the_unscaled_true_lapse_price_simultaneously_at_every_mark_of_each_fixed_physical_cut
