import Word17Vectors
import Bind17Check000
import Bind17Check001
import Bind17Check002
import Bind17Check003
import Bind17Check004
import Bind17Check005
import Bind17Check006
import Bind17Check007
import Bind17Check008
import Bind17Check009
import Bind17Check010
import Bind17Check011
import Bind17Check012
import Bind17Check013
import Bind17Check014
import Bind17Check015
import Bind17Check016
import Bind17Check017
import Bind17Check018
import Bind17Check019
import Bind17Check020
import Bind17Check021
import Bind17Check022
import Bind17Check023
import Bind17Check024
import Bind17Check025
import Bind17Check026
import Bind17Check027
import Bind17Check028
import Bind17Check029
import Bind17Check030
import Bind17Check031
import Bind17Check032
import Bind17Check033
import Bind17Check034
import Bind17Check035
import Bind17Check036
import Bind17Check037
import Bind17Check038
import Bind17Check039
import Bind17Check040
import Bind17Check041
import Bind17Check042
import Bind17Check043
import Bind17Check044
import Bind17Check045
import Bind17Check046
import Bind17Check047

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind18_span_09 : ∀ i, 107 ≤ i → i < 215 → word17nyVector i = pack17Right (fx17Filled bind17A (-dot17Shift i)) := by
  have merge (P : ℕ → Prop) (a b c : ℕ)
      (h : ∀ i, a ≤ i → i < b → P i) (g : ∀ i, b ≤ i → i < c → P i) :
      ∀ i, a ≤ i → i < c → P i := by
    intro i hi hi'
    rcases lt_or_ge i b with e|e
    · exact h i hi e
    exact g i e hi'
  have one (P : ℕ → Prop) (a : ℕ) (h : P a) : ∀ i, a ≤ i → i < a+1 → P i := by
    intro i hi hi'
    have : i = a := by omega
    exact this.symm ▸ h
  let P := fun i : ℕ => word17nyVector i = pack17Right (fx17Filled bind17A (-dot17Shift i))
  exact
    (merge P 107 161 215
      (merge P 107 134 161
        (merge P 107 120 134
          (merge P 107 113 120
            (merge P 107 110 113
              (merge P 107 108 110
                (one P 107 (by exact (show word17nyVector 107 = word17nyData107 by decide +kernel).trans (by exact bind17_ny_107)))
                (merge P 108 109 110
                  (one P 108 (by exact (show word17nyVector 108 = word17nyData108 by decide +kernel).trans (by exact bind17_ny_108)))
                  (one P 109 (by exact (show word17nyVector 109 = word17nyData109 by decide +kernel).trans (by exact bind17_ny_109)))))
              (merge P 110 111 113
                (one P 110 (by exact (show word17nyVector 110 = word17nyData110 by decide +kernel).trans (by exact bind17_ny_110)))
                (merge P 111 112 113
                  (one P 111 (by exact (show word17nyVector 111 = word17nyData111 by decide +kernel).trans (by exact bind17_ny_111)))
                  (one P 112 (by exact (show word17nyVector 112 = word17nyData112 by decide +kernel).trans (by exact bind17_ny_112))))))
            (merge P 113 116 120
              (merge P 113 114 116
                (one P 113 (by exact (show word17nyVector 113 = word17nyData113 by decide +kernel).trans (by exact bind17_ny_113)))
                (merge P 114 115 116
                  (one P 114 (by exact (show word17nyVector 114 = word17nyData114 by decide +kernel).trans (by exact bind17_ny_114)))
                  (one P 115 (by exact (show word17nyVector 115 = word17nyData115 by decide +kernel).trans (by exact bind17_ny_115)))))
              (merge P 116 118 120
                (merge P 116 117 118
                  (one P 116 (by exact (show word17nyVector 116 = word17nyData116 by decide +kernel).trans (by exact bind17_ny_116)))
                  (one P 117 (by exact (show word17nyVector 117 = word17nyData117 by decide +kernel).trans (by exact bind17_ny_117))))
                (merge P 118 119 120
                  (one P 118 (by exact (show word17nyVector 118 = word17nyData118 by decide +kernel).trans (by exact bind17_ny_118)))
                  (one P 119 (by exact (show word17nyVector 119 = word17nyData119 by decide +kernel).trans (by exact bind17_ny_119)))))))
          (merge P 120 127 134
            (merge P 120 123 127
              (merge P 120 121 123
                (one P 120 (by exact (show word17nyVector 120 = word17nyData120 by decide +kernel).trans (by exact bind17_ny_120)))
                (merge P 121 122 123
                  (one P 121 (by exact (show word17nyVector 121 = word17nyData121 by decide +kernel).trans (by exact bind17_ny_121)))
                  (one P 122 (by exact (show word17nyVector 122 = word17nyData122 by decide +kernel).trans (by exact bind17_ny_122)))))
              (merge P 123 125 127
                (merge P 123 124 125
                  (one P 123 (by exact (show word17nyVector 123 = word17nyData123 by decide +kernel).trans (by exact bind17_ny_123)))
                  (one P 124 (by exact (show word17nyVector 124 = word17nyData124 by decide +kernel).trans (by exact bind17_ny_124))))
                (merge P 125 126 127
                  (one P 125 (by exact (show word17nyVector 125 = word17nyData125 by decide +kernel).trans (by exact bind17_ny_125)))
                  (one P 126 (by exact (show word17nyVector 126 = word17nyData126 by decide +kernel).trans (by exact bind17_ny_126))))))
            (merge P 127 130 134
              (merge P 127 128 130
                (one P 127 (by exact (show word17nyVector 127 = word17nyData127 by decide +kernel).trans (by exact bind17_ny_127)))
                (merge P 128 129 130
                  (one P 128 (by exact (show word17nyVector 128 = word17nyData128 by decide +kernel).trans (by exact bind17_ny_128)))
                  (one P 129 (by exact (show word17nyVector 129 = word17nyData129 by decide +kernel).trans (by exact bind17_ny_129)))))
              (merge P 130 132 134
                (merge P 130 131 132
                  (one P 130 (by exact (show word17nyVector 130 = word17nyData130 by decide +kernel).trans (by exact bind17_ny_130)))
                  (one P 131 (by exact (show word17nyVector 131 = word17nyData131 by decide +kernel).trans (by exact bind17_ny_131))))
                (merge P 132 133 134
                  (one P 132 (by exact (show word17nyVector 132 = word17nyData132 by decide +kernel).trans (by exact bind17_ny_132)))
                  (one P 133 (by exact (show word17nyVector 133 = word17nyData133 by decide +kernel).trans (by exact bind17_ny_133))))))))
        (merge P 134 147 161
          (merge P 134 140 147
            (merge P 134 137 140
              (merge P 134 135 137
                (one P 134 (by exact (show word17nyVector 134 = word17nyData134 by decide +kernel).trans (by exact bind17_ny_134)))
                (merge P 135 136 137
                  (one P 135 (by exact (show word17nyVector 135 = word17nyData135 by decide +kernel).trans (by exact bind17_ny_135)))
                  (one P 136 (by exact (show word17nyVector 136 = word17nyData136 by decide +kernel).trans (by exact bind17_ny_136)))))
              (merge P 137 138 140
                (one P 137 (by exact (show word17nyVector 137 = word17nyData137 by decide +kernel).trans (by exact bind17_ny_137)))
                (merge P 138 139 140
                  (one P 138 (by exact (show word17nyVector 138 = word17nyData138 by decide +kernel).trans (by exact bind17_ny_138)))
                  (one P 139 (by exact (show word17nyVector 139 = word17nyData139 by decide +kernel).trans (by exact bind17_ny_139))))))
            (merge P 140 143 147
              (merge P 140 141 143
                (one P 140 (by exact (show word17nyVector 140 = word17nyData140 by decide +kernel).trans (by exact bind17_ny_140)))
                (merge P 141 142 143
                  (one P 141 (by exact (show word17nyVector 141 = word17nyData141 by decide +kernel).trans (by exact bind17_ny_141)))
                  (one P 142 (by exact (show word17nyVector 142 = word17nyData142 by decide +kernel).trans (by exact bind17_ny_142)))))
              (merge P 143 145 147
                (merge P 143 144 145
                  (one P 143 (by exact (show word17nyVector 143 = word17nyData143 by decide +kernel).trans (by exact bind17_ny_143)))
                  (one P 144 (by exact (show word17nyVector 144 = word17nyData144 by decide +kernel).trans (by exact bind17_ny_144))))
                (merge P 145 146 147
                  (one P 145 (by exact (show word17nyVector 145 = word17nyData145 by decide +kernel).trans (by exact bind17_ny_145)))
                  (one P 146 (by exact (show word17nyVector 146 = word17nyData146 by decide +kernel).trans (by exact bind17_ny_146)))))))
          (merge P 147 154 161
            (merge P 147 150 154
              (merge P 147 148 150
                (one P 147 (by exact (show word17nyVector 147 = word17nyData147 by decide +kernel).trans (by exact bind17_ny_147)))
                (merge P 148 149 150
                  (one P 148 (by exact (show word17nyVector 148 = word17nyData148 by decide +kernel).trans (by exact bind17_ny_148)))
                  (one P 149 (by exact (show word17nyVector 149 = word17nyData149 by decide +kernel).trans (by exact bind17_ny_149)))))
              (merge P 150 152 154
                (merge P 150 151 152
                  (one P 150 (by exact (show word17nyVector 150 = word17nyData150 by decide +kernel).trans (by exact bind17_ny_150)))
                  (one P 151 (by exact (show word17nyVector 151 = word17nyData151 by decide +kernel).trans (by exact bind17_ny_151))))
                (merge P 152 153 154
                  (one P 152 (by exact (show word17nyVector 152 = word17nyData152 by decide +kernel).trans (by exact bind17_ny_152)))
                  (one P 153 (by exact (show word17nyVector 153 = word17nyData153 by decide +kernel).trans (by exact bind17_ny_153))))))
            (merge P 154 157 161
              (merge P 154 155 157
                (one P 154 (by exact (show word17nyVector 154 = word17nyData154 by decide +kernel).trans (by exact bind17_ny_154)))
                (merge P 155 156 157
                  (one P 155 (by exact (show word17nyVector 155 = word17nyData155 by decide +kernel).trans (by exact bind17_ny_155)))
                  (one P 156 (by exact (show word17nyVector 156 = word17nyData156 by decide +kernel).trans (by exact bind17_ny_156)))))
              (merge P 157 159 161
                (merge P 157 158 159
                  (one P 157 (by exact (show word17nyVector 157 = word17nyData157 by decide +kernel).trans (by exact bind17_ny_157)))
                  (one P 158 (by exact (show word17nyVector 158 = word17nyData158 by decide +kernel).trans (by exact bind17_ny_158))))
                (merge P 159 160 161
                  (one P 159 (by exact (show word17nyVector 159 = word17nyData159 by decide +kernel).trans (by exact bind17_ny_159)))
                  (one P 160 (by exact (show word17nyVector 160 = word17nyData160 by decide +kernel).trans (by exact bind17_ny_160)))))))))
      (merge P 161 188 215
        (merge P 161 174 188
          (merge P 161 167 174
            (merge P 161 164 167
              (merge P 161 162 164
                (one P 161 (by exact (show word17nyVector 161 = word17nyData161 by decide +kernel).trans (by exact bind17_ny_161)))
                (merge P 162 163 164
                  (one P 162 (by exact (show word17nyVector 162 = word17nyData162 by decide +kernel).trans (by exact bind17_ny_162)))
                  (one P 163 (by exact (show word17nyVector 163 = word17nyData163 by decide +kernel).trans (by exact bind17_ny_163)))))
              (merge P 164 165 167
                (one P 164 (by exact (show word17nyVector 164 = word17nyData164 by decide +kernel).trans (by exact bind17_ny_164)))
                (merge P 165 166 167
                  (one P 165 (by exact (show word17nyVector 165 = word17nyData165 by decide +kernel).trans (by exact bind17_ny_165)))
                  (one P 166 (by exact (show word17nyVector 166 = word17nyData166 by decide +kernel).trans (by exact bind17_ny_166))))))
            (merge P 167 170 174
              (merge P 167 168 170
                (one P 167 (by exact (show word17nyVector 167 = word17nyData167 by decide +kernel).trans (by exact bind17_ny_167)))
                (merge P 168 169 170
                  (one P 168 (by exact (show word17nyVector 168 = word17nyData168 by decide +kernel).trans (by exact bind17_ny_168)))
                  (one P 169 (by exact (show word17nyVector 169 = word17nyData169 by decide +kernel).trans (by exact bind17_ny_169)))))
              (merge P 170 172 174
                (merge P 170 171 172
                  (one P 170 (by exact (show word17nyVector 170 = word17nyData170 by decide +kernel).trans (by exact bind17_ny_170)))
                  (one P 171 (by exact (show word17nyVector 171 = word17nyData171 by decide +kernel).trans (by exact bind17_ny_171))))
                (merge P 172 173 174
                  (one P 172 (by exact (show word17nyVector 172 = word17nyData172 by decide +kernel).trans (by exact bind17_ny_172)))
                  (one P 173 (by exact (show word17nyVector 173 = word17nyData173 by decide +kernel).trans (by exact bind17_ny_173)))))))
          (merge P 174 181 188
            (merge P 174 177 181
              (merge P 174 175 177
                (one P 174 (by exact (show word17nyVector 174 = word17nyData174 by decide +kernel).trans (by exact bind17_ny_174)))
                (merge P 175 176 177
                  (one P 175 (by exact (show word17nyVector 175 = word17nyData175 by decide +kernel).trans (by exact bind17_ny_175)))
                  (one P 176 (by exact (show word17nyVector 176 = word17nyData176 by decide +kernel).trans (by exact bind17_ny_176)))))
              (merge P 177 179 181
                (merge P 177 178 179
                  (one P 177 (by exact (show word17nyVector 177 = word17nyData177 by decide +kernel).trans (by exact bind17_ny_177)))
                  (one P 178 (by exact (show word17nyVector 178 = word17nyData178 by decide +kernel).trans (by exact bind17_ny_178))))
                (merge P 179 180 181
                  (one P 179 (by exact (show word17nyVector 179 = word17nyData179 by decide +kernel).trans (by exact bind17_ny_179)))
                  (one P 180 (by exact (show word17nyVector 180 = word17nyData180 by decide +kernel).trans (by exact bind17_ny_180))))))
            (merge P 181 184 188
              (merge P 181 182 184
                (one P 181 (by exact (show word17nyVector 181 = word17nyData181 by decide +kernel).trans (by exact bind17_ny_181)))
                (merge P 182 183 184
                  (one P 182 (by exact (show word17nyVector 182 = word17nyData182 by decide +kernel).trans (by exact bind17_ny_182)))
                  (one P 183 (by exact (show word17nyVector 183 = word17nyData183 by decide +kernel).trans (by exact bind17_ny_183)))))
              (merge P 184 186 188
                (merge P 184 185 186
                  (one P 184 (by exact (show word17nyVector 184 = word17nyData184 by decide +kernel).trans (by exact bind17_ny_184)))
                  (one P 185 (by exact (show word17nyVector 185 = word17nyData185 by decide +kernel).trans (by exact bind17_ny_185))))
                (merge P 186 187 188
                  (one P 186 (by exact (show word17nyVector 186 = word17nyData186 by decide +kernel).trans (by exact bind17_ny_186)))
                  (one P 187 (by exact (show word17nyVector 187 = word17nyData187 by decide +kernel).trans (by exact bind17_ny_187))))))))
        (merge P 188 201 215
          (merge P 188 194 201
            (merge P 188 191 194
              (merge P 188 189 191
                (one P 188 (by exact (show word17nyVector 188 = word17nyData188 by decide +kernel).trans (by exact bind17_ny_188)))
                (merge P 189 190 191
                  (one P 189 (by exact (show word17nyVector 189 = word17nyData189 by decide +kernel).trans (by exact bind17_ny_189)))
                  (one P 190 (by exact (show word17nyVector 190 = word17nyData190 by decide +kernel).trans (by exact bind17_ny_190)))))
              (merge P 191 192 194
                (one P 191 (by exact (show word17nyVector 191 = word17nyData191 by decide +kernel).trans (by exact bind17_ny_191)))
                (merge P 192 193 194
                  (one P 192 (by exact (show word17nyVector 192 = word17nyData192 by decide +kernel).trans (by exact bind17_ny_192)))
                  (one P 193 (by exact (show word17nyVector 193 = word17nyData193 by decide +kernel).trans (by exact bind17_ny_193))))))
            (merge P 194 197 201
              (merge P 194 195 197
                (one P 194 (by exact (show word17nyVector 194 = word17nyData194 by decide +kernel).trans (by exact bind17_ny_194)))
                (merge P 195 196 197
                  (one P 195 (by exact (show word17nyVector 195 = word17nyData195 by decide +kernel).trans (by exact bind17_ny_195)))
                  (one P 196 (by exact (show word17nyVector 196 = word17nyData196 by decide +kernel).trans (by exact bind17_ny_196)))))
              (merge P 197 199 201
                (merge P 197 198 199
                  (one P 197 (by exact (show word17nyVector 197 = word17nyData197 by decide +kernel).trans (by exact bind17_ny_197)))
                  (one P 198 (by exact (show word17nyVector 198 = word17nyData198 by decide +kernel).trans (by exact bind17_ny_198))))
                (merge P 199 200 201
                  (one P 199 (by exact (show word17nyVector 199 = word17nyData199 by decide +kernel).trans (by exact bind17_ny_199)))
                  (one P 200 (by exact (show word17nyVector 200 = word17nyData200 by decide +kernel).trans (by exact bind17_ny_200)))))))
          (merge P 201 208 215
            (merge P 201 204 208
              (merge P 201 202 204
                (one P 201 (by exact (show word17nyVector 201 = word17nyData201 by decide +kernel).trans (by exact bind17_ny_201)))
                (merge P 202 203 204
                  (one P 202 (by exact (show word17nyVector 202 = word17nyData202 by decide +kernel).trans (by exact bind17_ny_202)))
                  (one P 203 (by exact (show word17nyVector 203 = word17nyData203 by decide +kernel).trans (by exact bind17_ny_203)))))
              (merge P 204 206 208
                (merge P 204 205 206
                  (one P 204 (by exact (show word17nyVector 204 = word17nyData204 by decide +kernel).trans (by exact bind17_ny_204)))
                  (one P 205 (by exact (show word17nyVector 205 = word17nyData205 by decide +kernel).trans (by exact bind17_ny_205))))
                (merge P 206 207 208
                  (one P 206 (by exact (show word17nyVector 206 = word17nyData206 by decide +kernel).trans (by exact bind17_ny_206)))
                  (one P 207 (by exact (show word17nyVector 207 = word17nyData207 by decide +kernel).trans (by exact bind17_ny_207))))))
            (merge P 208 211 215
              (merge P 208 209 211
                (one P 208 (by exact (show word17nyVector 208 = word17nyData208 by decide +kernel).trans (by exact bind17_ny_208)))
                (merge P 209 210 211
                  (one P 209 (by exact (show word17nyVector 209 = word17nyData209 by decide +kernel).trans (by exact bind17_ny_209)))
                  (one P 210 (by exact (show word17nyVector 210 = word17nyData210 by decide +kernel).trans (by exact bind17_ny_210)))))
              (merge P 211 213 215
                (merge P 211 212 213
                  (one P 211 (by exact (show word17nyVector 211 = word17nyData211 by decide +kernel).trans (by exact bind17_ny_211)))
                  (one P 212 (by exact (show word17nyVector 212 = word17nyData212 by decide +kernel).trans (by exact bind17_ny_212))))
                (merge P 213 214 215
                  (one P 213 (by exact (show word17nyVector 213 = word17nyData213 by decide +kernel).trans (by exact bind17_ny_213)))
                  (one P 214 (by exact (show word17nyVector 214 = word17nyData214 by decide +kernel).trans (by exact bind17_ny_214))))))))))

end Selection
