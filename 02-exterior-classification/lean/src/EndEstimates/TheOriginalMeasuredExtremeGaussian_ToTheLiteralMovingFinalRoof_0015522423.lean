import C30RTod6TheActualChosenDegenerateGaussianHeadOwnsItsRawFourOrientedPhysicalFieldsAndEveryJetNearTheFinalGraph
import C30RTod6TheActualFinalGaussLapseOnItsOwnChargedFixedAlphaSectionPaysAllItsSpatialJetsFromTheTrueUncutClockAndErnstFactor
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
universe uM uS uFill
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- The same charged Gaussian as the original final graph carries all of
its metric, four actual forms, Killing, and ADM entries onto the graph
at once.  The three tangent columns are the derivatives of this very
graph in the Gaussian, not independent estimates on formal vectors. -/
theorem c30rTod6_the_actual_moving_roof_of_the_final_section_pulls_its_whole_true_spacetime_field_book_and_all_three_tangent_columns_to_one_spatial_room
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][PreconnectedSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(ch:ChartedSpace Ω ↥i.val)(man:letI:=ch;IsManifold I₂ ∞ ↥i.val)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)(l:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (trace:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (a:ℝ)(target:e.target=Ioi a×ˢ(univ:Set ↥i.val))(u:Q→ℝ):
    letI:ChartedSpace Ω ↥i.val:=ch
    letI:IsManifold I₂ ∞ ↥i.val:=man
    ∀B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
    C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B→
    ∀(b:ℝ),max a l<b→∀(h:ℝ×↥i.val→ℝ),ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set ↥i.val))→
    (∀d>b,∀α,h (d,α)=orientedStationaryTime B.up 1*u (e.symm (d,D.P.eval (-h (d,α)) (B.Φ (α,-(Real.exp (-d)*h (d,α)))))))→
    ∀j:↥i.val,let k:=chartAt Ω j
      let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
      let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
      let X:=originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ
      let w:=fun ε (x:V₃)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
      let jf:=fun ε=>actualGraphTiltedRepackImmersion (w ε)
      let g:=fun ε=>Ψ∘jf ε
      let q:=fun ε (x:V₃)=>e.symm (-Real.log (ε*x 0),D.P.eval (-(w ε x/ε)) (B.Φ (k.symm (x 1,x 2),-(x 0*w ε x))))
      ∀r>0,(∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,
         ‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ)→
      ∃d>0, closedBall p d⊆closedBall p r ∧ ∃η>0,let U:=ball p d; let K:=closedBall p (d/2)
      (∀ε∈Ioo (0:ℝ) η,∀x∈U,let z:=g ε x; let m:=X ε z; let T:=N.a⁻¹ • H.T m
        m=(N.product (u (q ε x),q ε x)).val ∧ q ε x∈e.source ∧
        ContMDiffAt STModel STModel ∞ (X ε) z ∧
        mfderiv STModel STModel (X ε) z (originalSharpCorotatingWrittenVelocity D.P.eval B.up j ε z)=H.T m ∧
        (1:ℝ)/4≤((1-knActualRawPhysicalMarkedErnst H N m)/2).re ∧ (1:ℝ)/2≤1+H.g m T T) ∧
      ∀(ι:Type)(L:Filter ι)(ε:ι→ℝ), (∀t,ε t∈Ioo (0:ℝ) η) → Tendsto ε L (𝓝[>] (0:ℝ)) →
       C30RTod6EndFieldJets L U K (fun t=>g (ε t)) ∧
       (∀a:Ix4,∀i:Ix3,C30RTod6EndFieldJets L U K (fun t x=>(fderiv ℝ (g (ε t)) x (endUnitAxis i)) a)) ∧
       (∀a:Ix4,C30RTod6EndFieldJets L U K (fun t x=>originalSharpCorotatingWrittenVelocity D.P.eval B.up j (ε t) (g (ε t) x) a)) ∧
       (∀F:MetricField M,C30RTod6OneOfTheTrueOriginalExtremeForms N.orientation adm.electric adm.magnetic F→
         ∀a b:Ix4,C30RTod6EndFieldJets L U K (fun t x=>restMassActualNativeSpacetimeTensorPull (X (ε t)) F (g (ε t) x) a b)) ∧
       ∀m:Fin 3,C30RTod6EndFieldJets L U K (fun t x=>let z:=X (ε t) (g (ε t) x);
         originalSharpADMPotentialSlot m (adm.electric z,adm.magnetic z,adm.twist z)):=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  intro B geom b ba h hs back j k p Ψ X w jf g q r rp jets
  obtain ⟨R₀,Rp,δ₀,δp,reg,marg,time,forms,pot⟩:=
    c30rTod6_the_measured_charged_head_of_the_final_section_has_the_actual_metric_Faraday_Komar_and_both_physical_duals_uniformly_in_every_raw_spacetime_jet
      adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap N.orientation B geom j
  let z₀:=actualAxisRepack.symm ((0:ℝ),p)
  let x₀:=Ψ z₀
  let V₀:=ball x₀ R₀
  let K₀:=closedBall x₀ (R₀/2)
  let V₁:=ball x₀ (R₀/2)
  obtain ⟨O₀,δr,A₀,A₁,v₀,l₁,m₀,D₀,L₀,_,_,_,_,_,_,_,_,p₀,room,_⟩:=B.raw j
  have sm:= c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
    k B.Φ (-1) B.φS (contMDiffOn_chart (I:=I₂) (n:=∞) (x:=j)) (B.inverseAngle j) B.φ₀ B.φa
  have psi:ContDiffOn ℝ ∞ Ψ (O₀:Set E):=sm.2.2.1.mono (fun z hz=>(room hz).1)
  let W:Opens E:=⟨(O₀:Set E)∩Ψ ⁻¹' V₁,psi.continuousOn.isOpen_inter_preimage O₀.isOpen isOpen_ball⟩
  have at0:z₀∈W:=⟨p₀,mem_ball_self (half_pos Rp)⟩
  obtain ⟨d,dp,dr,Sroof,Sc,_,SW,_,θ,θp,fit⟩:=
    c30rTod6_the_single_true_subcritical_fixed_alpha_roof_has_one_compact_event_buffer_for_every_late_scale_on_its_original_angle j b h hs (B.inverseAngle j) W r rp at0 jets
  obtain ⟨δe,δep,event⟩:=c30rTod6_each_small_physical_scale_of_this_fixed_alpha_roof_hits_its_own_uncut_section_directly_from_the_actual_clock_and_relabel N Qe e D.P l a B target u b ba h back
  let η:=min δ₀ (min θ δe)
  have ηp:0<η:=lt_min δp (lt_min θp δep)
  have pre{t:ℝ}(ht:t∈Ioo (0:ℝ) η):t∈Ioo (0:ℝ) δ₀ ∧ t∈Ioo (0:ℝ) θ ∧ t∈Ioo (0:ℝ) δe:=
    ⟨⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,⟨ht.1,ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
      ⟨ht.1,ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  let U:=ball p d
  let K:=closedBall p (d/2)
  have ku:K⊆U:=closedBall_subset_ball (half_lt_self dp)
  have vos:K₀⊆V₀:=closedBall_subset_ball (half_lt_self Rp)
  have ss(t:ℝ)(ht:t∈Ioo (0:ℝ) η):MapsTo (jf t) U Sroof:=fun _ hx=>(fit t (pre ht).2.1).2 (ball_subset_closedBall hx)
  have gm(t:ℝ)(ht:t∈Ioo (0:ℝ) η):MapsTo (g t) U K₀:=fun _ hx=>ball_subset_closedBall (SW (ss t ht hx)).2
  refine ⟨d,dp,dr,η,ηp,?_,?_⟩
  · intro t ht x hx
    have h₁:=reg t (pre ht).1
    have zV:=vos (gm t ht hx)
    have rE:=event j t (pre ht).2.2 x (room (SW (ss t ht hx)).1)
    exact ⟨rE.1,rE.2,h₁.1.contMDiffAt (isOpen_ball.mem_nhds zV),h₁.2.2 _ zV,marg t (pre ht).1 _ zV⟩
  intro ι L ε hε co
  have lt0(a:ℝ)(pa:0<a):∀ᶠt in L,ε t∈Ioo (0:ℝ) a:=
    co.eventually (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pa)))
  have roof:C30RTod6EndFieldJets L U K (fun t=>w (ε t)):=by
    refine ⟨fun t=>(fit _ (pre (hε t)).2.1).1,?_⟩
    intro n
    obtain ⟨c,c0,ξ,ξp,rate⟩:=jets (1/2) (by constructor <;> norm_num) n
    refine ⟨c,c0,?_⟩
    filter_upwards [lt0 ξ ξp,lt0 1 zero_lt_one] with t hv hv1 x hx
    exact (rate (ε t) hv x (dr (ball_subset_closedBall (ku hx)))).trans
      (mul_le_of_le_one_right c0 (Real.rpow_le_one hv1.1.le hv1.2.le (by norm_num)))
  have idjet:=C30RTod6EndFieldJets.fixed (l:=L) (id:V₃→V₃) isOpen_ball (isCompact_closedBall _ _) ku contDiffOn_id
  have jfjet:C30RTod6EndFieldJets L U K (fun t=>jf (ε t)):=
    (roof.pair idjet isOpen_ball ku).readAll isOpen_ball ku actualAxisRepack.symm actualAxisRepack.symm.contDiff
  have gs:C30RTod6EndFieldJets L U K (fun t=>g (ε t)):=
    jfjet.read isOpen_ball ku Ψ W Sroof W.isOpen Sc SW (psi.mono (fun _ hz=>hz.1))
       (fun t _ hx=>SW (ss _ (hε t) hx)) (Eventually.of_forall (fun t _ hx=>ss _ (hε t) (ku hx)))
  have pull(f:ℝ→E→ℝ)(fjet:C30RTod6RawChargedFieldJetsOn K₀ V₀ δ₀ f):
      C30RTod6EndFieldJets L U K (fun t x=>f (ε t) (g (ε t) x)):=by
    have fj : C30RTod6EndFieldJets L V₀ K₀ (fun t=>f (ε t)):=by
      refine ⟨fun t=>fjet.1 _ (pre (hε t)).1,?_⟩
      intro n
      obtain ⟨c,cp,price⟩:=fjet.2 n
      exact ⟨c,cp,Eventually.of_forall (fun t=>price _ (pre (hε t)).1)⟩
    exact fj.comp gs isOpen_ball isOpen_ball ku (fun t _ hx=>vos (gm _ (hε t) hx)) (Eventually.of_forall (fun t _ hx=>gm _ (hε t) (ku hx)))
  refine ⟨gs,?_,fun a=>pull _ (time a),fun F hf a b=>pull _ (forms F hf a b),fun m=>pull _ (pot m)⟩
  intro a i
  have fg: C30RTod6EndFieldJets L U K (fun t=>(axisRead a)∘g (ε t)):=gs.readAll isOpen_ball ku (axisRead a) (axisRead a).contDiff
  apply (fg.coordDeriv isOpen_ball ku (endUnitAxis i)).eqOn isOpen_ball ku
  intro t x hx
  have dif:=((gs.1 t).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have fd:= (axisRead a).hasFDerivAt.comp x dif.hasFDerivAt
  change (axisRead a) (fderiv ℝ (g (ε t)) x (endUnitAxis i))=fderiv ℝ ((axisRead a)∘g (ε t)) x (endUnitAxis i)
  exact (congrArg (fun L:V₃→L[ℝ]ℝ=>L (endUnitAxis i)) fd.fderiv).symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_moving_roof_of_the_final_section_pulls_its_whole_true_spacetime_field_book_and_all_three_tangent_columns_to_one_spatial_room
