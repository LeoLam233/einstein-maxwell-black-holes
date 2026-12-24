import TOD2_WEDGE_ACTUAL_FIXED_SMOOTH_BOX_R3
import TOD2_WEDGE_TRUE_ONE_SIDE_JET_READS_ACTUAL_VOL_PATH
import TOD2_WEDGE_ACTUAL_INWARD_ANCHOR_CHOSEN_AFTER_BOX_R4

/-! The true one-sided graph jet has a C² extension across
its lip. Choose the fixed comparison box first, and only
then pick the inward physical anchor. This needs no
preexisting solution on the exterior of the original side. -/
namespace EMClassification
open Set Filter Function GeodesicPath
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4940
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 4880000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))
local notation "V" => (X×X×J)

omit [CompleteSpace E] in
private theorem norm_actual_wedge_anchored_autonomous_smooth
    (F:X×J→X→L[ℝ]X→L[ℝ]ℝ) (hF:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (normWedgeAnchoredAutonomousHessian F) := by
  have d : ContDiff ℝ ∞ (fun y:V=>y.1) := contDiff_fst
  have q : ContDiff ℝ ∞ (fun y:V=>y.2.1) := contDiff_fst.comp contDiff_snd
  have j : ContDiff ℝ ∞ (fun y:V=>y.2.2) := contDiff_snd.comp contDiff_snd
  have row : ContDiff ℝ ∞ (fun y:V=>y.2.2.2) := contDiff_snd.comp j
  have f : ContDiff ℝ ∞ (fun y:V=>F (y.2.1,y.2.2)) := hF.comp (q.prodMk j)
  exact contDiff_const.prodMk (d.prodMk ((row.clm_apply d).prodMk (f.clm_apply d)))

omit [CompleteSpace E] in
private theorem norm_actual_wedge_anchored_phase_seed_smooth (T:ℝ) :
    ContDiff ℝ ∞ (normWedgeAnchoredPhaseStart (E:=E) T) := by
  have x : ContDiff ℝ ∞ (fun p:V=>p.1) := contDiff_fst
  have y : ContDiff ℝ ∞ (fun p:V=>p.2.1) := contDiff_fst.comp contDiff_snd
  have j : ContDiff ℝ ∞ (fun p:V=>p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((y.sub x).const_smul T⁻¹).prodMk (x.prodMk j)

theorem norm_actual_wedge_true_side_first_jet_smooth_extension
    [ProperSpace V] [CompleteSpace V]
    (a:E→ℝ) (S:Set E) (cs:Convex ℝ S) (top C:ℝ)
    (lip:∀x∈S,∀y∈S,|a x-a y|≤C*‖x-y‖)
    (o:X) (j:J) (cut:o.2=a o.1) (base:o.1∈S) (htop:o.2<top)
    (f:X→ℝ) (F:X×J→X→L[ℝ]X→L[ℝ]ℝ) (Freg:ContDiff ℝ ∞ F)
    (reg:∀x∈originalWedgeEpigraph a S top,DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ (fderiv ℝ f) x)
    (hessian:∀x∈originalWedgeEpigraph a S top,
      fderiv ℝ (fderiv ℝ f) x=F (x,normOriginalWedgeFirstJet f x))
    (lim:Tendsto (fun t:ℝ=>normOriginalWedgeFirstJet f (o.1,o.2+t)) (𝓝[>] (0:ℝ)) (𝓝 j))
    (jet:∀r>0,∃l>0,∀x∈originalWedgeEpigraph a S top,
      ‖x-o‖<l→‖normOriginalWedgeFirstJet f x-j‖<r) :
    ∃U:Set X,IsOpen U ∧ o∈U ∧ ∃ext:X→J,
      ContDiffOn ℝ ∞ ext U ∧ ∀q∈U∩originalWedgeEpigraph a S top,
        ext q=normOriginalWedgeFirstJet f q := by
  let V₀ : V := (0,o,j)
  let W := normWedgeAnchoredAutonomousHessian F
  have Wc := norm_actual_wedge_anchored_autonomous_smooth F Freg
  have eq : W V₀=0 := by simp [W,V₀,normWedgeAnchoredAutonomousHessian]
  obtain ⟨T,K,r,T0,K0,r0,TK,Compare,O,Oo,pO,sol,regS,_seed,law⟩ :=
    actualWedgePhase_fixedBox_smooth_comparison W Wc V₀ eq
  obtain ⟨l,l0,ll⟩ := jet r r0
  obtain ⟨ρ,ρ0,stay⟩ := norm_actual_wedge_anchored_arc_stays_equilibrium_ball T r l T0 r0 l0
    f (originalWedgeEpigraph a S top) o j ll
  let I := normWedgeAnchoredPhaseStart (E:=E) T
  let N : Set V := I ⁻¹' O ∩
    ({p:V|p.1∈Metric.ball o ρ}∩{p:V|p.2.1∈Metric.ball o ρ})
  have IC := norm_actual_wedge_anchored_phase_seed_smooth (E:=E) T
  have No : IsOpen N := (Oo.preimage IC.continuous).inter
    ((Metric.isOpen_ball.preimage continuous_fst).inter
      (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)))
  have Np : (o,o,j)∈N := by
    change I (o,o,j)∈O ∧ o∈Metric.ball o ρ ∧ o∈Metric.ball o ρ
    have I₀ : I (o,o,j)=V₀ := by simp [I,V₀,normWedgeAnchoredPhaseStart]
    rw [I₀]
    exact ⟨pO,Metric.mem_ball_self ρ0,Metric.mem_ball_self ρ0⟩
  obtain ⟨p,P,_pbase,U,Uo,U₀,rp⟩ := norm_actual_wedge_anchor_after_fixed_open_box
    a S o top C cut base htop f j lim N No Np
  let seed := fun q:X=>I (p,q,normOriginalWedgeFirstJet f p)
  let t : TimeBox T := ⟨T,⟨by linarith only [T0],le_rfl⟩⟩
  let B := C(TimeBox T,V)
  let L : B→ₗ[ℝ]V :=
    { toFun := fun q=>q t
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  let ev : B→L[ℝ]V := L.mkContinuous 1 (fun (q:B)=>
    by
      change ‖q t‖≤1*‖q‖
      simpa only [one_mul] using (ContinuousMap.norm_coe_le_norm q t))
  let ext := fun q:X=>(ev (sol (seed q))).2.2
  have seedC : ContDiff ℝ ∞ seed :=
    IC.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have MS : MapsTo seed U O := fun q hq=>(rp q hq).1.1
  have Sc : ContDiffOn ℝ ∞ (sol∘seed) U := regS.comp seedC.contDiffOn MS
  have ev2 : ContDiff ℝ ∞ (fun ξ:B=>ev ξ) := by fun_prop
  have er : ContDiffOn ℝ ∞ (fun q:X=>ev (sol (seed q))) U :=
    ev2.contDiffOn.comp Sc (mapsTo_univ _ _)
  have EC : ContDiffOn ℝ ∞ ext U := er.snd.snd
  refine ⟨U,Uo,U₀,ext,EC,fun q hq=>?_⟩
  have Box (p:V) (hp:p∈N) : I p∈O ∧ p.1∈Metric.ball o ρ ∧ p.2.1∈Metric.ball o ρ :=
    ⟨hp.1,hp.2.1,hp.2.2⟩
  obtain ⟨qm,qr⟩ := rp q hq.1
  obtain ⟨qO,pr,qρ⟩ := Box (p,q,normOriginalWedgeFirstJet f p) qm
  have realBall (u:ℝ) (hu:u∈Icc (0:ℝ) T) :
      normWedgeActualRescaledPath T p q f u∈Metric.ball V₀ r := by
    have U : u/T∈Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 T0.le,(div_le_iff₀ T0).mpr (by simpa using hu.2)⟩
    exact stay p pr q qρ u hu
      (original_wedge_inward_anchor_to_open_side_all_segment a S cs top C lip p q P.1 hq.2 P.2.2 qr _ U)
  have one := norm_actual_wedge_terminal_candidate_reads_true_inside_first_jet
    a S cs top C lip p q P.1 hq.2 P.2.2 qr f F (Freg.of_le (by decide)) reg hessian T K r T0 K0.le TK V₀ Compare realBall
    (sol (seed q)) (law _ qO).1 (law _ qO).2
  exact one

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_true_side_first_jet_smooth_extension
