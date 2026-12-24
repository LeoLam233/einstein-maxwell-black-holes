import CAUSAL_ACTUAL_COVER_STATIONARY_ORDER
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A stationary time translation reflects as well as preserves the original
nonzero future causal cone. For the reverse implication no artificial
time orientation on the receiving end is needed. -/
private theorem originalStationaryFutureCausalIff
    (H:ClassificationInput (M:=M) (S:=S))(t:ℝ)(p:M)(v:TVec p):
    FutureCausal H.g H.timeDirection (H.flow.eval t p)
      (mfderiv STModel STModel (H.flow.eval t) p v) ↔ FutureCausal H.g H.timeDirection p v:=by
  let D:=mfderiv STModel STModel (H.flow.eval t) p
  refine ⟨?_,H.stationary_futureCausal t p v⟩
  intro f
  have g:H.g p v v≤0:=le_of_eq_of_le ((H.metric_stationary t).2 p v v) f.1
  have nz:v≠0:=by
    intro eq
    have d:H.g (H.flow.eval t p) (D v) (H.timeDirection (H.flow.eval t p))<0:=f.2
    rw [eq,map_zero,map_zero,_root_.zero_apply] at d
    exact (lt_irrefl (0:ℝ)) d
  have nt:H.g p v (H.timeDirection p)≠0:=fun eq=>(not_le_of_gt (H.timelike_direction p))
    (actualLorentz_causalPerp_nonnegative H.g H.lorentz p v (H.timeDirection p) nz g eq)
  refine ⟨g,?_⟩
  by_contra! bad
  have pos:0<H.g p v (H.timeDirection p):=lt_of_le_of_ne bad nt.symm
  have opposite:FutureCausal H.g H.timeDirection p (-v):=by
    refine ⟨?_,?_⟩
    · simpa only [map_neg,neg_apply,neg_neg] using g
    · simpa only [map_neg,neg_apply] using neg_lt_zero.mpr pos
  have no:=H.stationary_futureCausal t p (-v) opposite
  have r:H.g (H.flow.eval t p) (D (-v)) (H.timeDirection (H.flow.eval t p))<0:=no.2
  simp only [map_neg,neg_apply] at r
  exact (not_lt_of_ge (le_of_lt (neg_lt_zero.mp r))) f.2

/-- Transport the very same physical native reference frame by the original flow,
rather than re-comparing its matrix in an unrelated metric or angular frame.
Both rescaled covectors and the *entire* target dual causal cone are literally
the same in the transported components; hence the same §7 aperture and
radial/clock norm ratio work for all, even unbounded, real stationary time. -/
theorem ClassificationInput.the_actual_stationary_transport_of_the_balanced_physical_frame_keeps_the_whole_original_future_covector_cone_and_the_written_log_time_and_radius_at_arbitrary_translation
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (F:E→M)(fd:MDifferentiableAt 𝓘(ℝ,E) STModel F 0)
    (t rad:M→ℝ)(td:DifferentiableAt ℝ (t∘F) 0)(s:ℝ):
    let G:=H.flow.eval s ∘ F
    let t':=fun p:M=>t (H.flow.eval (-s) p)+s
    let rad':=rad ∘ H.flow.eval (-s)
    let D:=mfderiv 𝓘(ℝ,E) STModel F 0
    let J:=mfderiv 𝓘(ℝ,E) STModel G 0
    let A:Set (E→L[ℝ]ℝ):={a|∀ v:E,FutureCausal H.g H.timeDirection (F 0) (D v)→0<a v}
    let B:Set (E→L[ℝ]ℝ):={a|∀ v:E,FutureCausal H.g H.timeDirection (G 0) (J v)→0<a v}
    let T:=fderiv ℝ (t∘F) 0
    let R:=fderiv ℝ (rad∘F) 0
    let T':=fderiv ℝ (t'∘G) 0
    let R':=fderiv ℝ (rad'∘G) 0
    G 0=H.flow.eval s (F 0) ∧ t'∘G=(fun v=>t (F v)+s) ∧ rad'∘G=rad∘F ∧
    (∀v:E,J v=mfderiv STModel STModel (H.flow.eval s) (F 0) (D v)) ∧
    B=A ∧ T'=T ∧ R'=R ∧ ∀c C:ℝ,
      (Metric.ball T' (c*‖T'‖)⊆B ∧ ‖R'‖≤C*‖T'‖)↔(Metric.ball T (c*‖T‖)⊆A ∧ ‖R‖≤C*‖T‖):=by
  intro G t' rad' D J A B T R T' R'
  have rev(p:M):H.flow.eval (-s) (H.flow.eval s p)=p:=by rw [←H.flow.add,neg_add_cancel,H.flow.zero]
  have tg:t'∘G=(fun v=>t (F v)+s):=by funext v;change t (H.flow.eval (-s) (H.flow.eval s (F v)))+s=_;rw [rev]
  have rg:rad'∘G=rad∘F:=by funext v;change rad (H.flow.eval (-s) (H.flow.eval s (F v)))=rad (F v);rw [rev]
  have φ:MDifferentiableAt STModel STModel (H.flow.eval s) (F 0):=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have jet(v:E):J v=mfderiv STModel STModel (H.flow.eval s) (F 0) (D v):=
    congrArg (fun Q:E→L[ℝ]TVec (G 0)=>Q v) (mfderiv_comp 0 φ fd)
  have same(v:E):FutureCausal H.g H.timeDirection (G 0) (J v)↔FutureCausal H.g H.timeDirection (F 0) (D v):=by
    rw [jet]
    exact originalStationaryFutureCausalIff H s (F 0) (D v)
  have BA:B=A:=by
    ext a
    exact ⟨fun h v f=>h v ((same v).mpr f),fun h v f=>h v ((same v).mp f)⟩
  have tt:T'=T:=by
    change fderiv ℝ (t'∘G) 0=fderiv ℝ (t∘F) 0
    rw [tg]
    exact (td.hasFDerivAt.add_const s).fderiv
  have rr:R'=R:=congrArg (fun f:E→ℝ=>fderiv ℝ f 0) rg
  exact ⟨rfl,tg,rg,jet,BA,tt,rr,fun c C=>by rw [BA,tt,rr]⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_stationary_transport_of_the_balanced_physical_frame_keeps_the_whole_original_future_covector_cone_and_the_written_log_time_and_radius_at_arbitrary_translation
