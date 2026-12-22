import ProofAtlas

namespace ProofAtlas.Checkpoints

alias localization := LiebOxford.budget_drop
alias momentEstimate := LiebOxford.score_loss
alias transfer := LiebOxford.Transfer.exists_improving_move
alias arrayWitness := LiebOxford.b_witness
alias particleCap := LiebOxford.Transfer.support_reduction
alias kernelSplit := LiebOxford.split_coulomb
alias kernelLayers := LiebOxford.coulomb_factor
alias rounding := LiebOxford.round_level_family
alias particleWitness := LiebOxford.fixed_particle_witness
alias snapping := LiebOxford.snap_and_round
alias boundedEncoding := LiebOxford.encode_bounded_piece
alias ballStep := LiebOxford.Local.ball_localization
alias liebOxford := LiebOxford.sharp_lieb_oxford
alias effectiveSeries := LiebOxford.theorem_1_1
alias particleReduction := LiebOxford.theorem_1_2
alias fixedNumber := LiebOxford.uniform_fixed
alias remainder := LiebOxford.sharp_remainder
alias scanError := LiebOxford.enumerate_error
alias scanRegisters := LiebOxford.running_size

end ProofAtlas.Checkpoints
